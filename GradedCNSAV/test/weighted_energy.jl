using Gridap.Arrays: Table
using Gridap.Geometry: FaceLabeling, UnstructuredDiscreteModel, UnstructuredGrid,
                       UnstructuredGridTopology

# Six unequal triangles share an interior vertex. No tensor-product
# coordinates enter either the geometry or the initial velocity.
function hexagon_model()
    points = [Point(-1.,0.), Point(0.,-1.), Point(2.,-1.), Point(3.,1.),
              Point(1.,2.), Point(-1.,1.), Point(1.,0.25)]
    cells = Table([Int32[7,i,mod1(i+1,6)] for i in 1:6])
    grid = UnstructuredGrid(points, cells, [ReferenceFE(TRI,lagrangian,Float64,1)],
                            fill(Int8(1),6))
    topology = UnstructuredGridTopology(grid)
    UnstructuredDiscreteModel(grid, topology, FaceLabeling(topology))
end

# Curl of the product of the six affine side functions. The stream
# function vanishes along every edge, so the velocity has zero normal trace.
function hexagon_velocity(x)
    a,b,c = x[1]+x[2]+1, x[2]+1, 5-2x[1]+x[2]
    d,e,f = 5-x[1]-2x[2], 3+x[1]-2x[2], x[1]+1
    dx = b*c*d*e*f - 2a*b*d*e*f - a*b*c*e*f + a*b*c*d*f + a*b*c*d*e
    dy = b*c*d*e*f + a*c*d*e*f + a*b*d*e*f - 2a*b*c*e*f - 2a*b*c*d*f
    VectorValue(dy,-dx)/64
end

@testset "Stokes smoothing and the two error tests on a convex hexagon" for pair in (:TH,:MINI)
    fe = discretize(hexagon_model(), hexagon_velocity; pair, initial_degree=10)
    n = fe.nv
    M,K = Matrix(fe.mass),Matrix(fe.stiff)
    B = Matrix(fe.mixed[n+1:end,1:n])
    @test rank(B) == size(B,1)
    @test norm(B*fe.u) < 1e-12
    @test l2sq(fe,fe.u) > 1e-2

    mixed(H) = [H B'; B zeros(size(B,1),size(B,1))]
    rhs(u) = [u; zeros(size(B,1))]
    mass_factor = lu(mixed(M))
    stiff_factor = lu(mixed(K))
    stokes(u) = (mass_factor \ rhs(K*u))[1:n]
    inverse_stokes(u) = (stiff_factor \ rhs(M*u))[1:n]
    negative(u) = dot(u,M*inverse_stokes(u))
    @test norm(inverse_stokes(stokes(fe.u))-fe.u) < 1e-12

    for (N,κ) in ((8,5.0),(20,1/(1-0.76)))
        times = graded_grid(N,κ)
        steps = diff(times)
        C₀ = 1+maximum((times[i]+times[i+1])^2/(4times[i]*times[i+1]) for i in 3:N)
        energy(t,u) = C₀*negative(u)+t*l2sq(fe,u)
        shifted(t,u) = l2sq(fe,u+t*stokes(u))
        nonlinear = [copy(fe.u)]
        linear = [copy(fe.u)]
        work = Float64[]
        function observe(i,t,u,S,Q,Σ,_)
            s,k = times[i],steps[i]
            θ = i≤2 ? 1.0 : t/(s+t)
            old = linear[end]
            v = (mixed(M+θ*k*K) \ rhs((M-(1-θ)*k*K)*old))[1:n]
            @test shifted(t,v) ≤ shifted(s,old)+2e-13
            @test t^2*l2sq(fe,stokes(v)) ≤ l2sq(fe,fe.u)+2e-13
            if i≥3
                # Subtraction leaves exactly the convective load. Form it
                # in advective form independently of the solver's skew form.
                a = nonlinear[end]
                Y = velocity(fe,a+(k/(2steps[i-1]))*(a-nonlinear[end-1]))
                adv = GradedCNSAV.rt_project(fe.rt,Y)
                C = assemble_matrix((z,v)->∫((adv⋅∇(z))⋅v)*fe.dx,fe.V,fe.V)
                P = (mixed(M+θ*k*(K+C))\rhs(M*a))[1:n]
                load = assemble_velocity_load(fe,adv⋅∇(velocity(fe,P)))
                q = exp((s+t)/2)*Σ
                d = (mixed(M+θ*k*K)\rhs(load))[1:n]
                @test abs(dot(load,P)) < 2e-13
                @test norm(Q-P-θ*k*(1-q)*d) < 2e-12
                @test abs(dot(load,Q)+θ*k*(q-1)*dot(load,d)) < 2e-13
                @test S^2+l2sq(fe,u) ≤ 1+l2sq(fe,fe.u)+2e-13
                x,y = u-v,a-old
                W = Q-(θ*v+(1-θ)*old)
                @test norm(W-(t*x+s*y)/(s+t)) < 2e-13
                @test norm(B*W) < 2e-13
                L = energy(t,x)-energy(s,y)+k/2*(t/s*l2sq(fe,x)+s/t*l2sq(fe,y)) +
                    k*(t+s)*dot(W,K*W)+C₀*k/(s+t)*negative(x-y) +
                    k*(2C₀-(t+s)^2/(2t*s))*l2sq(fe,W)
                R = -2k*q*dot(load,C₀*inverse_stokes(W)+(s+t)/2*W)
                @test isapprox(L,R; rtol=5e-10,atol=2e-15)
                push!(work,R)
            end
            push!(linear,v)
            push!(nonlinear,copy(u))
        end
        evolve(fe,times; method=:endpoint,layer_end=last(times),observe)
        @test length(work) == N-2
        @test maximum(abs,work) > 1e-9
    end
end
# Integrate the minimizing elliptic problems in log(d). Rescale the
# large-d system by d⁻² so its pressure constraint stays well conditioned.
function interpolation_matrices(fe, r, spacing)
    n = fe.nv
    M, K = Matrix(fe.mass), Matrix(fe.stiff)
    B = Matrix(fe.mixed[n+1:end, 1:n])
    rhs = [M; zeros(size(B))]
    project = (fe.projection \ rhs)[1:n, :]
    # Extend the Stokes operator from X_h to the full coefficient space
    # by first projecting its input, just as in both arguments of H.
    stokes = (fe.projection \ [K*project; zeros(size(B))])[1:n, :]
    H = zeros(n, n)
    for s in -26.0:spacing:64.0
        a, b = exp(min(0.0, -2s)), exp(min(0.0, 2s))
        solve = [a*M+b*K B'; B zeros(size(B,1), size(B,1))] \ rhs
        # (u - R(d)u, v) = d² (∇R(d)u, ∇v) on the velocity kernel.
        H .+= (spacing*b*exp(-2r*s)) .* (solve[1:n, :]'*K*project)
    end
    H, H*stokes, stokes
end

# A large, fixed initial velocity puts the third scalar CN step on the
# negative branch of its propagator and the fourth on the positive one.
# The final steps use the original two-factor extrapolation.
@testset "SAV damping with sign changes and CN error work" for pair in (:TH,:MINI)
    amplitude = pair == :TH ? 10.0 : 30.0
    fe = discretize(hexagon_model(), x->amplitude*hexagon_velocity(x);
                    pair, initial_degree=10, corrections=1)
    nodes = [0.0,1/32,1/16,1/8,3/16,1/4,1/2,1.0]
    steps = diff(nodes)
    layer_end = nodes[5]
    states = [fe.u]
    scalars = [1.0]
    damping = Float64[]
    late_work = Float64[]
    nv = fe.nv
    np = size(fe.mixed,1)-nv
    p = 1.25
    Hr, Hp, Aₕ = interpolation_matrices(fe, p-1, 0.25)
    coarse, _, _ = interpolation_matrices(fe, p-1, 0.5)
    @test norm(Hr-coarse) < 1e-7*norm(Hr)
    @test norm(Hr-Hr') < 1e-12*norm(Hr)
    @test norm(Hp-Hp') < 1e-12*norm(Hp)
    @test dot(fe.u, Hp*fe.u) > 0
    z = ((fe.mixed+fe.diffusion) \ [fe.mass*fe.u; zeros(np)])[1:nv]
    dissipation = stage_dissipation = test_integral = 0.0
    function observe(i,t,u,S,Q,Σ,D)
        a,k = nodes[i],steps[i]
        startup = i ≤ 2
        θ = startup ? 1.0 : t ≤ layer_end ? t/(a+t) : 0.5
        ϑ = startup ? 1.0 : 0.5
        c = θ*k
        β = exp(startup ? t : (a+t)/2)
        s = scalars[end]
        old = states[end]
        y = startup ? old : old+(k/(2steps[i-1]))*(old-states[end-1])
        adv = GradedCNSAV.rt_project(fe.rt,velocity(fe,y))
        C = assemble_matrix((z,v)->∫((adv⋅∇(z))⋅v)*fe.dx,fe.V,fe.V)
        A = fe.mixed+c*fe.diffusion
        exact = ϑ*exp(-t)+(1-ϑ)*exp(-a)
        ε = β*exact-1
        δ = exp(-t)-exp(-a)+k*exact
        σ,σ₀ = S-exp(-t),s-exp(-a)
        σstage = ϑ*σ+(1-ϑ)*σ₀
        @test Σ ≈ ϑ*S+(1-ϑ)*s atol=5e-14
        @test β*Σ-1 ≈ β*σstage+ε atol=5e-14
        v,v₀ = exp(-t)*fe.u,exp(-a)*fe.u
        Z = θ*v+(1-θ)*v₀
        W = Q-Z
        if i ≥ 3
            # The clipped time representation is exact on both sides of
            # the cutoff, including the first CN step after prediction.
            ω₀,ω = min(a,layer_end),min(t,layer_end)
            e,e₀ = u-v,old-v₀
            @test norm((ω₀+ω)*W-ω*e-ω₀*e₀) ≤ 2e-13*(1+norm(u)+norm(old))
            norm₁(z) = dot(z,fe.stiff*z)
            pairing = dot(e-e₀,fe.stiff*W)
            for exponent in (1.0,1.25,2.0)
                mean_weight = (ω₀^(exponent-2)+ω^(exponent-2))/2
                half_gap = (ω₀^(exponent-2)-ω^(exponent-2))/2
                lhs = 2ω₀*ω*mean_weight*pairing
                rhs = ω^exponent*norm₁(e)-ω₀^exponent*norm₁(e₀) +
                    half_gap*(ω^2*norm₁(e)+ω₀^2*norm₁(e₀)) -
                    mean_weight*(ω^2-ω₀^2)*norm₁(W)
                @test lhs ≈ rhs atol=1e-11 rtol=1e-12
            end
            AW = (fe.projection \ [fe.stiff*W;zeros(np)])[1:nv]
            gradient_residual = (e-e₀)/k+AW
            left = ω^2*norm₁(e)-ω₀^2*norm₁(e₀)+k*ω₀*ω*l2sq(fe,AW)
            right = 2k*t*norm₁(W)+k*t^2*l2sq(fe,gradient_residual)
            @test left ≤ right+1e-11*(1+abs(right))
        end
        if t ≤ layer_end
            O = Matrix(A)
            O[1:nv,1:nv] .+= c*C
            P = (O\[fe.mass*old;zeros(np)])[1:nv]
            G = C*P
            w = (A\[G;zeros(np)])[1:nv]
            λ = c*β^2*dot(G,w)
            x = k*(1+λ)
            push!(damping,x)
            @test 0 ≤ c^2*dot(G,w) ≤ l2sq(fe,old)*(1+1e-12)
            @test abs(dot(G,P)) ≤ 1e-12*norm(G)*norm(P)
            @test norm(Q-P-c*(1-β*Σ)*w) ≤ 1e-12*norm(old)
            # Test the mass-space transport identity before projection.
            r = (A\[fe.mass*old;zeros(np)])[1:nv]
            @test norm(β*Σ*G-C*Q-(β*Σ-1)*(C*r)) ≤ 1e-12*norm(G)
            residual = σ-σ₀+x*σstage+δ+k*λ*ε/β
            @test abs(residual) ≤ 5e-13*(1+x)
            ρ = abs(1-(1-ϑ)*x)/(1+ϑ*x)
            @test 0 ≤ ρ ≤ 1
            @test x/(1+ϑ*x) ≈ (1-ρ)*(1-(1-ϑ)*x ≥ 0 ? 1 : x/2) atol=1e-12
            @test abs(σ) ≤ max(abs(σ₀),max(1,x/2)*abs(ε))+abs(δ)+5e-13
        else
            # Use a prescribed smooth comparison velocity and its actual
            # discrete residual, independently of the computed endpoint.
            G = C*y
            U = -fe.mass*(v-v₀)-k*fe.stiff*Z-k*(1+ε)*G
            g = k*β*dot(G,Z-y)-δ
            work = 2k*β*σstage*dot(G,W)
            push!(late_work,work)
            change = l2sq(fe,u-v)-l2sq(fe,old-v₀)
            viscous = 2k*dot(W,fe.stiff,W)
            scalar = σ^2-σ₀^2+2k*σstage^2
            @test change+viscous ≈ 2dot(U,W)-work atol=1e-10 rtol=1e-12
            @test scalar ≈ 2g*σstage+work atol=1e-10 rtol=1e-12
            @test change+viscous+scalar ≈ 2dot(U,W)+2g*σstage atol=1e-10 rtol=1e-12
        end
        # Reconstruct the pairing from the independently assembled advective
        # load. This checks the scalar contribution to the comparison energy.
        test_integral += k*(dot(z,fe.stiff*Q)+β*Σ*dot(z,G))
        dissipation += D
        stage_dissipation += 2k*dot(Q,fe.stiff*Q)
        @test dot(fe.u-u,fe.mass*z) ≈ test_integral atol=2e-11 rtol=1e-12
        comparison = l2sq(fe,fe.u-z)+2test_integral+1-S^2
        @test l2sq(fe,u-z)+dissipation ≈ comparison atol=2e-11 rtol=1e-12
        @test l2sq(fe,u-z)+stage_dissipation ≤ comparison+2e-11
        @test 1-S^2 ≤ 2*(t+abs(σ))+2e-14
        if i ≥ 3
            # The forcing is obtained from G, never from a time difference.
            F = -β*Σ*(fe.projection \ [G;zeros(np)])[1:nv]
            diffusion = Aₕ*Q
            mean_power = (ω₀^(p-2)+ω^(p-2))/2
            gap = (ω₀^(p-2)-ω^(p-2))/2
            multiplier = 2k*ω₀*ω*mean_power
            X, Y = dot(u,Hp*u), dot(old,Hp*old)
            nodal = gap*(ω^2*X+ω₀^2*Y)
            cost = dot(diffusion,Hr*diffusion)
            stage = mean_power*(ω^2-ω₀^2)*dot(Q,Hp*Q)
            lhs = ω^p*X-ω₀^p*Y+nodal+multiplier*cost
            rhs = stage+multiplier*dot(F,Hr*diffusion)
            @test lhs ≈ rhs atol=1e-10 rtol=2e-11
            @test dot(F,Hp*Q) ≈ dot(F,Hr*diffusion) atol=1e-10 rtol=1e-12
            if t ≤ layer_end
                @test nodal ≥ (ω₀/ω)^2/4*k*ω^(p-1)*(X+Y) > 0
                @test stage > 0
            else
                @test nodal == stage == 0
            end
        end
        push!(states,copy(u))
        push!(scalars,S)
    end
    result = evolve(fe,nodes; layer_end, method=:endpoint, observe)
    @test length(damping) == 4
    @test damping[3] > 2 > damping[4]
    @test length(late_work) == 3
    @test maximum(abs,late_work) > 1e-4
    @test result.eta_E < 1e-12
    @test result.eta_C < 1e-12
end
