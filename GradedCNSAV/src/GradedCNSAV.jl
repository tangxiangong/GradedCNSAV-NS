"""Time-weighted Crank–Nicolson discretization with a prescribed exponential SAV."""
module GradedCNSAV

using Gridap
using Gridap.Fields: linear_combination
using Gridap.Polynomials: MonomialBasis
using Gridap.ReferenceFEs: GenericRefFE, H1Conformity, LagrangianDofBasis,
                           ReferenceFEName, get_dof_basis, get_dof_to_comp,
                           get_dof_to_node, get_vertex_coordinates
using LinearAlgebra

export graded_grid, polygon_mesh, discretize, evolve, velocity, pressure, l2sq,
       assemble_velocity_load

include("RTProjection.jl")

"""
    graded_grid(N, κ=5; T=1.0)

Return `N+1` increasing Float64 nodes from zero to `T` on the graded mesh
with two initial steps `τ^κ` and subsequent steps `τ*dₙ/dₙₘₐₓ`. Here
`dₙ=(1+(n-2)/κ)^κ-(1+(n-3)/κ)^κ` and `dₙₘₐₓ=d_N`. Determine `τ<1` from
the total time. Require `κ>4`, `N≥3`, and positive finite `T`. Invalid
parameters or a grid outside Float64 resolution raise `ArgumentError`.
"""
function graded_grid(N::Integer, κ::Real=5; T=1.0)
    exponent,stop = Float64(κ),Float64(T)
    N ≥ 3 && isfinite(exponent) && exponent > 4 && isfinite(stop) && stop > 0 ||
        throw(ArgumentError("require N ≥ 3, κ > 4 and finite T > 0"))
    # Normalize with aₙ/a_N and telescope the sum of the power differences.
    # This avoids subtracting large nearly equal powers near the last step.
    increment(n) = -expm1(exponent*log1p(-inv(exponent+n-2)))
    last_increment = increment(N)
    ratios = [exp(exponent*log1p(-(N-n)/(exponent+N-2)))*increment(n)/last_increment
              for n in 3:N]
    sum_ratios = -expm1(-exponent*log1p((N-2)/exponent))/last_increment
    stop < 2+sum_ratios || throw(ArgumentError("increase N or reduce T to obtain τ < 1"))
    total(τ) = 2τ^exponent + τ*sum_ratios
    lower,upper = 0.0,1.0
    while true
        mid = (lower+upper)/2
        lower < mid < upper || break
        if total(mid) < stop
            lower = mid
        else
            upper = mid
        end
    end
    τ = abs(total(lower)-stop) < abs(total(upper)-stop) ? lower : upper
    δ = τ^exponent
    t = cumsum([0.0; δ; δ; τ .* ratios])
    t[end] = stop
    all(>(0),diff(t)) || throw(ArgumentError("grid is not representable at this precision"))
    maximum(diff(t)) < 1 || throw(ArgumentError("grid with τ < 1 is not representable at this precision"))
    t
end

"""
    polygon_mesh(m)

Triangulate the parallelogram spanned by `(2,0.3)` and `(0.4,1)` with
`m ≥ 2` subdivisions along each side. A smaller `m` raises `ArgumentError`.
"""
function polygon_mesh(m::Integer)
    m ≥ 2 || throw(ArgumentError("m must be at least 2"))
    simplexify(CartesianDiscreteModel((0,1,0,1),(m,m);
               map=x->Point(2x[1]+0.4x[2],0.3x[1]+x[2])))
end

struct MiniVelocity <: ReferenceFEName end

function Gridap.ReferenceFEs.ReferenceFE(p::Polytope, ::MiniVelocity)
    p == TRI || throw(ArgumentError("Stokes-MINI requires triangular cells"))
    T = VectorValue{2,Float64}
    # CartesianIndex uses one-based exponents. The scalar basis is
    # 1, x, y, and x*y - x^2*y - x*y^2.
    terms = CartesianIndex.(((1,1),(2,1),(1,2),(2,2),(3,2),(2,3)))
    monomials = MonomialBasis(Val(2),T,(2,2),collect(terms))
    weights = zeros(12,8)
    for j in 1:6
        weights[j,j] = 1
    end
    for j in 7:8
        weights[j,j] = 1
        weights[j+2,j] = weights[j+4,j] = -1
    end
    prebasis = linear_combination(weights,monomials)
    nodes = push!(copy(get_vertex_coordinates(p)),Point(1/3,1/3))
    dofs = LagrangianDofBasis(T,nodes)
    owned = [Int[] for _ in 1:num_faces(p)]
    for (dof,node) in enumerate(get_dof_to_node(dofs))
        push!(owned[node ≤ 3 ? node : length(owned)],dof)
    end
    GenericRefFE{MiniVelocity}(length(dofs),p,prebasis,dofs,H1Conformity(),nothing,owned)
end

Gridap.ReferenceFEs.get_order(::GenericRefFE{MiniVelocity}) = 3
Gridap.ReferenceFEs.get_dof_to_comp(reffe::GenericRefFE{MiniVelocity}) =
    get_dof_to_comp(get_dof_basis(reffe))

function solve_refined(factor,matrix,rhs,corrections)
    x = factor \ rhs
    for _ in 1:corrections
        x += factor \ (rhs - matrix*x)
    end
    x
end

"""
    discretize(model, u0; pair=:TH, boundary="boundary",
               initial_degree=12, quadrature_degree=pair == :MINI ? 8 : 6,
               corrections=0)

Assemble the Taylor–Hood or Stokes-MINI pair on affine triangles of a
simply connected polygon. Stokes-MINI has affine velocity enriched by one
cubic bubble per component and continuous affine pressure. Impose homogeneous
velocity data at tags `boundary`. Return the finite element spaces, mixed
matrices, the constrained mass projection of the initial field `u0` and
the solenoidal RT₁ projection data. Use `initial_degree` for the projection
load and `corrections` refinement steps in the mixed linear solves. Degrees
six for Taylor–Hood and eight for MINI integrate the discrete forms on
affine triangles. Invalid parameters raise `ArgumentError`.
"""
function discretize(model, u0; pair=:TH, boundary="boundary",
                    initial_degree=12, quadrature_degree=pair == :MINI ? 8 : 6,
                    corrections=0)
    pair in (:TH,:MINI) || throw(ArgumentError("unknown element pair $pair"))
    minimum_degree = pair == :MINI ? 8 : 6
    initial_degree isa Integer && initial_degree > 0 || throw(ArgumentError("invalid initial quadrature degree"))
    quadrature_degree isa Integer && quadrature_degree ≥ minimum_degree ||
        throw(ArgumentError("require quadrature degree ≥ $minimum_degree for $pair"))
    corrections isa Integer && corrections ≥ 0 || throw(ArgumentError("invalid refinement count"))
    velocity_reffe = pair == :MINI ? ReferenceFE(MiniVelocity()) :
                     ReferenceFE(lagrangian,VectorValue{2,Float64},2)
    V = TestFESpace(model, velocity_reffe;
                    conformity=:H1, dirichlet_tags=boundary)
    P = TestFESpace(model, ReferenceFE(lagrangian,Float64,1);
                    conformity=:H1, constraint=:zeromean)
    X = MultiFieldFESpace([V,P])
    Ω = Triangulation(model)
    dx = Measure(Ω,quadrature_degree)
    rt = rt_projector(Ω,dx)
    mass = assemble_matrix((u,v)->∫(u⋅v)*dx,V,V)
    stiff = assemble_matrix((u,v)->∫(∇(u)⊙∇(v))*dx,V,V)
    mixed = assemble_matrix(((u,p),(v,q))->∫(u⋅v - p*(∇⋅v) - q*(∇⋅u))*dx,X,X)
    diffusion = assemble_matrix(((u,p),(v,q))->∫(∇(u)⊙∇(v))*dx,X,X)
    dx0 = Measure(Ω,initial_degree)
    rhs = assemble_vector(((v,q),)->∫(v⋅u0)*dx0,X)
    projection = lu(mixed)
    nv = num_free_dofs(V)
    u = solve_refined(projection,mixed,rhs,corrections)[1:nv]
    (; V, P, X, Ω, dx, mass, stiff, mixed, diffusion, projection, rt, nv, u, corrections)
end

"""Return the Gridap velocity field with the free velocity coefficients `u`."""
velocity(fe,u) = FEFunction(fe.V,u)

"""
    pressure(fe, p)

Reconstruct the mean-zero Gridap pressure field from the free multiplier
coordinates supplied to `observe_pressure`. The same map applies to their
time integrals. A wrong number of entries raises `DimensionMismatch`.
"""
function pressure(fe,p)
    length(p) == num_free_dofs(fe.P) || throw(DimensionMismatch("wrong pressure dimension"))
    FEFunction(fe.P,p)
end

"""Return the squared mass norm of a velocity coefficient vector on `fe`."""
l2sq(fe,u) = dot(u,fe.mass,u)

function checked_load(fe,load)
    load isa AbstractVector{<:Real} ||
        throw(ArgumentError("the velocity load must be a real vector"))
    length(load) == fe.nv ||
        throw(DimensionMismatch("expected $(fe.nv) free velocity test entries, got $(length(load))"))
    f = load isa Vector{Float64} ? load : Float64[x for x in load]
    all(isfinite,f) || throw(ArgumentError("the velocity load must be finite in Float64"))
    f
end

"""
    assemble_velocity_load(fe, field; degree=nothing)

Assemble the entries `∫ field ⋅ vᵢ` for the free velocity tests of `fe`.
`field` may be a spatial function returning a two-component Gridap `VectorValue`
or a compatible cell field. The default quadrature is `fe.dx`. Supply a
positive integer `degree` to change it. The result is a weak load vector
with no pressure rows or mass inversion. Invalid degrees and nonfinite
loads raise `ArgumentError`.
"""
function assemble_velocity_load(fe,field;degree=nothing)
    isnothing(degree) || (degree isa Integer && degree > 0) ||
        throw(ArgumentError("the load quadrature degree must be a positive integer"))
    dx = isnothing(degree) ? fe.dx : Measure(fe.Ω,degree)
    checked_load(fe,assemble_vector(v->∫(v⋅field)*dx,fe.V))
end

skew_density(adv,y,v) = ((adv⋅∇(y))⋅v - (adv⋅∇(v))⋅y)/2

# Fully coupled weak stage equations on V × P × ℝ. The pressure multiplier
# absorbs the time scaling. The constant-field equation is normalized by |Ω|.
function coupled_stage(fe,space,area,adv,y,u,s,c,c_s,ν,γ,β,fbar)
    dx = fe.dx
    old = velocity(fe,u)
    form((Q,p,S),(v,q,r)) = ∫(Q⋅v + c*ν*(∇(Q)⊙∇(v)) - p*(∇⋅v) - q*(∇⋅Q)
        + c*β*S*skew_density(adv,y,v) - c_s*β*r*skew_density(adv,y,Q)
        + (1+c_s*γ)*S*r/area)*dx
    load((v,q,r)) = ∫(old⋅v+s*r/area)*dx
    op = AffineFEOperator(form,load,space,space)
    if !isnothing(fbar)
        # Consecutive fields put the free velocity tests first in V × P × ℝ.
        view(get_vector(op),1:fe.nv) .+= c .* fbar
    end
    solution = solve(op)
    Q,_,S = solution
    # The component FE function has already shifted its gauge. Keep the
    # original mixed coordinates so pressure(fe,p) applies that shift once.
    multiplier = view(get_free_dof_values(solution),fe.nv+1:size(fe.mixed,1))
    collect(get_free_dof_values(Q)),only(get_free_dof_values(S)),multiplier
end

# A nearby shifted Stokes LU is a preconditioner only. Both right-hand
# sides must satisfy the current weak matrix, including its pressure rows.
function reuse_stokes(factor,matrix,rhs,tol)
    x = factor \ rhs
    scales = [norm(col,Inf) for col in eachcol(rhs)]
    for _ in 1:12
        residual = rhs-matrix*x
        if all(j->norm(view(residual,:,j),Inf) ≤ tol*scales[j],axes(rhs,2))
            return x
        end
        x += factor \ residual
    end
    nothing
end

# The two stage weights need not coincide. Scaling by cβ gives
# the same Schur equation without squaring a possibly large coefficient.
function stage_coefficients(s,c,c_s,γ,β,ga,gd)
    ρ = c*β
    ρ_s = c_s*β
    isfinite(ρ) && isfinite(ρ_s) ||
        throw(OverflowError("the SAV step factor exceeds floating-point range"))
    damping = 1+c_s*γ
    if iszero(gd)
        Σ = (s+ρ_s*ga)/damping
    elseif ρ > 1 && (ρ > sqrt(floatmax(Float64)) || abs(gd) > floatmax(Float64)/ρ/ρ_s ||
                     abs(ga) > floatmax(Float64)/ρ_s)
        w = (s/ρ_s+ga)/(damping/ρ/ρ_s+gd)
        return w/ρ,w,w/c
    else
        Σ = (s+ρ_s*ga)/(damping+ρ*ρ_s*gd)
    end
    Σ,ρ*Σ,β*Σ
end

function solve_block(fe, factor, factor_scale, matrix, scale, rhs, reuse_fraction, tol)
    if factor_scale == scale
        return solve_refined(factor,matrix,rhs,fe.corrections),factor,scale
    end
    if factor_scale > 0 && abs(scale-factor_scale) ≤ reuse_fraction*factor_scale
        response = reuse_stokes(factor,matrix,rhs,tol)
        isnothing(response) || return response,factor,factor_scale
    end
    factor = lu(matrix)
    solve_refined(factor,matrix,rhs,fe.corrections),factor,scale
end

"""
    evolve(fe, t; ν=1.0, γ=1.0, layer_end=last(t)/32, subdivisions=1, method=:elimination,
           reuse_fraction=0.0, solve_tol=1e-13, average_load=nothing, observe=...,
           observe_pressure=nothing)

Advance the projected velocity and a scalar initialized at one. The reference
scalar is exp(−γt), with a positive finite damping parameter γ. Use
`γ=1/last(t)` to match the paper when the final time differs from one.
Both variables start with two backward Euler steps. The scalar uses the
arithmetic mean thereafter. In the initial interval ending at layer_end
(including at least two steps), the new velocity has weight b/(a+b) on
(a,b] after the two starts. One linear Oseen predictor supplies the
transported velocity and one Stokes response completes SAV elimination.
The convecting field is the solenoidal RT₁ projection of the old velocity
at startup and of the midpoint extrapolation on later steps. Outside the
initial interval, both velocity factors are extrapolated and the original
Crank–Nicolson SAV pair uses two right-hand sides with the same Stokes
matrix. The scalar is advanced exactly once per interval. An unrepresentable
exponential coefficient raises an OverflowError.
Use `:elimination`, `:endpoint` or `:coupled`. A positive `reuse_fraction`
allows nearby Stokes factors to be reused subject to `solve_tol`.

For a forced run, `average_load(a,b)` is called once per actual interval,
including each substep. Return the time average of the force acting on
all `fe.nv` free velocity tests in their assembly order. This can be an
H⁻¹ functional. For a physical mean field use `assemble_velocity_load`.
The vector is read without mutation. A wrong length raises `DimensionMismatch`.
Invalid parameters or loads raise `ArgumentError`.

If supplied, `observe_pressure(n,a,b,p)` receives physical pressure
coordinates on each actual interval (a,b] including the two Euler starts.
Use `pressure(fe,p)` for the mean-zero field. The callback receives a fresh
vector and can retain it. The comparison target is the interval mean.

`observe(n,t,u,s,Q,Σ,D)` receives the endpoint velocity and SAV,
their two stage values and the nonnegative joint dissipation. The result
contains the final velocity u, scalar s, maximum step tau, stepwise and
cumulative joint energy defects eta_E and eta_C, the greatest positive
increment Gplus, external work and total dissipation sum_D. Defects and
growth are relative to the initial joint energy.
"""
function evolve(fe, t; ν=1.0, γ=1.0, layer_end=isempty(t) ? 0.0 : last(t)/32,
                subdivisions::Integer=1, method=:elimination, reuse_fraction=0.0, solve_tol=1e-13,
                average_load=nothing, observe=(args...)->nothing, observe_pressure=nothing)
    ks = diff(t)
    length(ks) ≥ 2 && first(t) == 0 && all(k->isfinite(k) && k>0,ks) ||
        throw(ArgumentError("need two or more positive steps from zero"))
    isfinite(layer_end) && 0 < layer_end ≤ last(t) ||
        throw(ArgumentError("the initial layer must end in (0,T]"))
    subdivisions ≥ 1 || throw(ArgumentError("subdivisions must be positive"))
    if subdivisions > 1
        # Keep substep lengths equal within each parent. The stage weight varies with time.
        # Preserve the parent's right endpoint exactly for nodal comparisons.
        ks = repeat(ks ./ subdivisions; inner=subdivisions)
        t = [first(t); [j==subdivisions ? t[i+1] : t[i]+(t[i+1]-t[i])*(j/subdivisions)
            for i in 1:length(t)-1 for j in 1:subdivisions]]
        all(>(0),diff(t)) || throw(ArgumentError("substeps below floating-point time resolution"))
    end
    isfinite(ν) && ν > 0 || throw(ArgumentError("require positive finite viscosity"))
    isfinite(γ) && γ > 0 || throw(ArgumentError("require positive finite SAV damping"))
    0 ≤ reuse_fraction < 1 || throw(ArgumentError("reuse_fraction must be in [0,1)"))
    0 < solve_tol < 1 || throw(ArgumentError("solve_tol must be in (0,1)"))
    u = copy(fe.u)
    older = u
    s = 1.0
    H0 = l2sq(fe,u)+s^2
    normalization = H0
    H = H0
    totalD = total_work = defect = growth = 0.0
    method in (:elimination,:endpoint,:coupled) || throw(ArgumentError("unknown solution method $method"))
    coupled = method == :coupled ? MultiFieldFESpace([fe.V,fe.P,ConstantFESpace(fe.Ω)]) : nothing
    area = method == :coupled ? sum(∫(1)*fe.dx) : 1.0
    matrix_scale = factor_scale = -1.0
    factor = fe.projection
    matrix = fe.mixed
    # Both backsolves preserve their right-hand sides. Overwrite the two
    # velocity blocks each step and keep the divergence rows identically zero.
    rhs = zeros(size(fe.mixed,1),2)
    dx = fe.dx
    for (n,k) in enumerate(ks)
        startup = n ≤ 2
        in_layer = startup || t[n+1] ≤ layer_end
        θ = startup ? 1.0 : in_layer ? inv(1+t[n]/t[n+1]) : 0.5
        θ_s = startup ? 1.0 : 0.5
        c = θ*k
        c_s = θ_s*k
        β = exp(γ*(startup ? t[n+1] : (t[n]+t[n+1])/2))
        isfinite(β) || throw(OverflowError("the exponential SAV factor is not finite"))
        fbar = isnothing(average_load) ? nothing : checked_load(fe,average_load(t[n],t[n+1]))
        scale = c*ν
        if (method != :coupled || in_layer) && scale != matrix_scale
            matrix = fe.mixed + scale*fe.diffusion
            matrix_scale = scale
        end

        ξ = startup ? u : u + (k/(2ks[n-1]))*(u-older)
        adv = rt_project(fe.rt,velocity(fe,ξ))
        endpoint = method == :endpoint
        if method != :coupled || in_layer
            advance = view(rhs,1:fe.nv,1)
            mul!(advance,fe.mass,u)
            if endpoint && !startup
                advance .-= ((1-θ)*k*ν) .* (fe.stiff*u)
            end
            if !isnothing(fbar)
                advance .+= (endpoint ? k : c) .* fbar
            end
        end
        if in_layer
            # Keep the advecting field fixed and solve for the transported
            # predictor. The SAV step itself has two known factors.
            convection = assemble_matrix(
                ((z,p),(v,r))->∫(skew_density(adv,z,v))*dx,fe.X,fe.X)
            oseen = matrix+c*convection
            if endpoint && !startup
                advance .-= ((1-θ)*k) .* (view(convection,1:fe.nv,1:fe.nv)*u)
            end
            full_p = solve_refined(lu(oseen),oseen,view(rhs,:,1),fe.corrections)
            p0 = view(full_p,1:fe.nv)
            predictor = endpoint && !startup ? θ .* p0 .+ (1-θ) .* u : p0
        else
            predictor = ξ
        end
        y = velocity(fe,predictor)
        if method == :coupled
            Q,Σ,multiplier = coupled_stage(fe,coupled,area,adv,y,u,s,c,c_s,ν,γ,β,fbar)
            if !isnothing(observe_pressure)
                observe_pressure(n,t[n],t[n+1],multiplier ./ c)
            end
        else
            g = assemble_vector(v->∫(skew_density(adv,y,v))*dx,fe.V)
            rhs[1:fe.nv,2] = g
            if in_layer
                response,factor,factor_scale = solve_block(fe,factor,factor_scale,matrix,scale,
                    view(rhs,:,2:2),reuse_fraction,solve_tol)
                full_d = view(response,:,1)
                # P = R(u+c f)-c R G. Reconstruct the missing first Stokes
                # response algebraically, in the same pressure coordinates.
                full_a = full_p + (endpoint ? k : c)*full_d
            else
                ad,factor,factor_scale = solve_block(fe,factor,factor_scale,matrix,scale,
                    rhs,reuse_fraction,solve_tol)
                full_a,full_d = view(ad,:,1),view(ad,:,2)
            end
            a,d = view(full_a,1:fe.nv),view(full_d,1:fe.nv)
            stage_a = endpoint && !startup ? θ .* a .+ (1-θ) .* u : a
            Σ,w,q = stage_coefficients(s,c,c_s,γ,β,dot(g,stage_a),dot(g,d))
            Q = stage_a .- w .* d
            if !isnothing(observe_pressure)
                scale_p = endpoint ? k : c
                rows = fe.nv+1:size(fe.mixed,1)
                p = view(full_a,rows) ./ scale_p .- q .* view(full_d,rows)
                observe_pressure(n,t[n],t[n+1],p)
            end
            if endpoint
                next_u = startup ? Q : a .- (w/θ) .* d
            end
        end
        if !endpoint
            next_u = startup ? Q : u + (Q-u)/θ
        end
        next_s = startup ? Σ : 2Σ-s
        D = 2k*(ν*dot(Q,fe.stiff,Q)+γ*Σ^2) +
            (2θ-1)*l2sq(fe,next_u-u)+(2θ_s-1)*(next_s-s)^2
        next_H = l2sq(fe,next_u)+next_s^2
        work = 0.0
        if !isnothing(fbar)
            work += 2k*dot(fbar,Q)
        end
        defect = max(defect,abs(next_H-H+D-work))
        growth = max(growth,next_H-H)
        totalD += D
        total_work += work
        older,u,s,H = u,next_u,next_s,next_H
        observe(n,t[n+1],u,s,Q,Σ,D)
    end
    (;u,s,tau=maximum(ks),eta_E=defect/normalization,
      eta_C=abs(H+totalD-H0-total_work)/normalization,Gplus=growth/normalization,
      work=total_work,sum_D=totalD)
end

end
