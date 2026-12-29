using GradedCNSAV, Gridap, LinearAlgebra, Test
BLAS.set_num_threads(1)

# Polynomial stream function vanishing with its gradient on the parallelogram.
function sample_velocity(x)
    ξ,η = (x[1]-0.4x[2])/1.88,(-0.3x[1]+2x[2])/1.88
    f(t) = t^2*(1-t)^2
    df(t) = 2t*(1-t)*(1-2t)
    a,b = df(ξ)*f(η),f(ξ)*df(η)
    64*VectorValue(-0.4a+2b,-a+0.3b)/1.88
end

@testset "Graded grid and mesh contracts" begin
    @test_throws ArgumentError graded_grid(2)
    @test_throws ArgumentError graded_grid(10,4)
    @test_throws ArgumentError graded_grid(10,Inf)
    @test_throws ArgumentError graded_grid(10;T=0.0)
    @test_throws ArgumentError graded_grid(3;T=3.0)
    @test_throws ArgumentError polygon_mesh(1)
    mesh = polygon_mesh(3)
    @test num_cells(Triangulation(mesh)) == 18
    @test sum(∫(1)*Measure(Triangulation(mesh),2)) ≈ 1.88
    @test_throws ArgumentError discretize(mesh,sample_velocity;pair=:SV)
    for (N,κ,T) in ((3,5.0,1.0),(12,4.25,0.6),(64,6.0,2.0),(128,9.0,0.1))
        t = graded_grid(N,κ;T)
        steps = diff(t)
        τ = maximum(steps)
        @test first(t)==0 && last(t)==T && length(t)==N+1
        @test all(>(0),steps) && τ<1
        κbig = BigFloat(κ)
        differences = [(1+(n-2)/κbig)^κbig-(1+(n-3)/κbig)^κbig for n in 3:N]
        ratios = differences ./ differences[end]
        total(τref) = 2τref^κbig+τref*sum(ratios)
        lo,hi = BigFloat(0),BigFloat(1)
        for _ in 1:210
            mid = (lo+hi)/2
            if total(mid) < BigFloat(T)
                lo = mid
            else
                hi = mid
            end
        end
        τref = (lo+hi)/2
        @test abs(steps[1]-Float64(τref^κbig)) ≤ 40eps(steps[1])
        @test steps[1]==steps[2]
        expected = Float64.(τref .* ratios)
        @test maximum(abs.(steps[3:end]-expected)) ≤ 50eps(T)
    end
end

@testset "Stokes-MINI velocity and pressure spaces" begin
    ref = ReferenceFE(TRI,GradedCNSAV.MiniVelocity())
    reffes = Gridap.ReferenceFEs
    @test reffes.num_dofs(ref) == 8
    @test reffes.get_order(ref) == 3
    @test length.(reffes.get_face_own_dofs(ref)) == [2,2,2,0,0,0,2]
    shapes = reffes.get_shapefuns(ref)
    dofs = reffes.get_dof_basis(ref)
    @test Gridap.Fields.evaluate(dofs,shapes) ≈ Matrix{Float64}(I,8,8)
    for x in (Point(0.0,0.0),Point(1.0,0.0),Point(0.0,1.0),Point(0.3,0.0),
              Point(0.4,0.6),Point(1/3,1/3),Point(0.21,0.53))
        values = Gridap.Fields.evaluate(shapes,x)
        λ = (1-x[1]-x[2],x[1],x[2])
        bubble = 27*prod(λ)
        for j in eachindex(values)
            node = reffes.get_dof_to_node(dofs)[j]
            comp = reffes.get_dof_to_comp(dofs)[j]
            value = node == 4 ? bubble : λ[node]-bubble/3
            expected = comp == 1 ? VectorValue(value,0.0) : VectorValue(0.0,value)
            @test norm(values[j]-expected) < 1e-14
        end
    end
    @test_throws ArgumentError discretize(polygon_mesh(2),sample_velocity;pair=:MINI,quadrature_degree=7)
    @test_throws ArgumentError discretize(CartesianDiscreteModel((0,1,0,1),(2,2)),sample_velocity;pair=:MINI)
    for (m,n) in ((2,2),(3,2),(4,3))
        model = simplexify(CartesianDiscreteModel((0,1,0,1),(m,n);
                             map=x->Point(x[1]+0.2x[2],x[2]+0.1x[1])))
        u0(x) = VectorValue(x[2]*(1-x[1]), x[1]^2-x[2])
        fe = discretize(model,u0;pair=:MINI)
        @test fe.nv == 2*((m-1)*(n-1)+2m*n)
        @test num_free_dofs(fe.P) == (m+1)*(n+1)-1
        B = fe.mixed[fe.nv+1:end,1:fe.nv]
        @test rank(Matrix(B)) == size(B,1)
        @test norm(B*fe.u,Inf) < 1e-12
        u = velocity(fe,fe.u)
        boundary = Measure(BoundaryTriangulation(model),8)
        interfaces = Measure(SkeletonTriangulation(model),8)
        @test abs(sum(∫(u⋅u)*boundary)) < 1e-13
        @test abs(sum(∫(jump(u)⋅jump(u))*interfaces)) < 1e-13
    end
end

@testset "Oseen and CN–SAV endpoint equations" for pair in (:TH,:MINI)
    fe = discretize(polygon_mesh(3),sample_velocity;pair)
    nodes = [0.0,1/32,1/16,1/8,3/16,7/32,1/4]
    parents = nodes[1:2:end]
    ν,γ = 0.7,1.3
    layer_end = 3/16
    nv,total = fe.nv,size(fe.mixed,1)
    pressure_dofs = nv+1:total
    B = fe.mixed[pressure_dofs,1:nv]
    force = assemble_velocity_load(fe,x->VectorValue(x[2],x[1]^2))
    k₁ = nodes[2]
    response = (fe.mixed+k₁*ν*fe.diffusion) \ [fe.mass*fe.u; zeros(total-nv)]
    @test norm(response[1:nv]-fe.u) > 1e-4
    @test_throws ArgumentError evolve(fe,nodes;method=:unknown)
    @test_throws ArgumentError evolve(fe,nodes;ν=0)
    @test_throws ArgumentError evolve(fe,nodes;γ=0)
    @test_throws ArgumentError evolve(fe,nodes;layer_end=0)
    @test_throws ArgumentError evolve(fe,nodes;layer_end=1)
    @test_throws OverflowError evolve(fe,nodes;γ=1e5)
    @test_throws ArgumentError evolve(fe,nodes;reuse_fraction=1)
    @test_throws ArgumentError evolve(fe,nodes;subdivisions=0)
    @test_throws ArgumentError evolve(fe,Float64[])
    @test_throws ArgumentError evolve(fe,[0.01,0.2,1.0])
    @test_throws ArgumentError evolve(fe,[0.0,0.1,0.1])
    @test_throws DimensionMismatch evolve(fe,nodes;average_load=(a,b)->zeros(fe.nv+1))
    @test_throws ArgumentError evolve(fe,nodes;average_load=(a,b)->zeros(fe.nv,1))
    @test_throws ArgumentError evolve(fe,nodes;average_load=(a,b)->fill(NaN,fe.nv))
    @test_throws ArgumentError assemble_velocity_load(fe,sample_velocity;degree=0)
    @test_throws DimensionMismatch pressure(fe,Float64[])
    @test assemble_velocity_load(fe,velocity(fe,fe.u)) ≈ fe.mass*fe.u

    function endpoint_reference(load, cutoff=layer_end)
        u = older = fe.u
        scalar = 1.0
        states = NamedTuple[]
        for n in 1:length(nodes)-1
            a,b = nodes[n],nodes[n+1]
            k = b-a
            startup = n ≤ 2
            predict = startup || b ≤ cutoff
            θ = startup ? 1.0 : predict ? b/(a+b) : 0.5
            ϑ = startup ? 1.0 : 0.5
            c,d = θ*k,ϑ*k
            β = exp(γ*(startup ? b : (a+b)/2))
            ξ = startup ? u : u+k/(2(a-nodes[n-1]))*(u-older)
            adv = GradedCNSAV.rt_project(fe.rt,velocity(fe,ξ))
            A = Matrix(fe.mixed+c*ν*fe.diffusion)
            base = [fe.mass*u+c*load;zeros(total-nv)]
            predictor = ξ
            if predict
                # Independently assemble the advective form and solve for P.
                C = assemble_matrix((z,v)->∫((adv⋅∇(z))⋅v)*fe.dx,fe.V,fe.V)
                O = copy(A)
                O[1:nv,1:nv] .+= c*C
                predictor = (O\base)[1:nv]
            end
            y = velocity(fe,predictor)
            g = assemble_vector(v->∫((adv⋅∇(y))⋅v)*fe.dx,fe.V)
            G = [g;zeros(total-nv)]
            @test abs(dot(g,predictor)) < 2e-12
            # Solve the full augmented *endpoint* equations, independently
            # of both the code's Schur formula and its mixed stage solve.
            L = [A (k*β*ϑ)*G; -(k*β*θ)*G' 1+k*γ*ϑ]
            velocity_rhs = fe.mass*u+k*(load-(1-θ)*ν*(fe.stiff*u)-β*(1-ϑ)*scalar*g)
            scalar_rhs = (1-k*γ*(1-ϑ))*scalar+k*β*(1-θ)*dot(g,u)
            sol = L \ [velocity_rhs;zeros(total-nv);scalar_rhs]
            next_u,next_s = sol[1:nv],sol[end]
            Q = θ*next_u+(1-θ)*u
            Σ = ϑ*next_s+(1-ϑ)*scalar
            D = 2k*(ν*dot(Q,fe.stiff,Q)+γ*Σ^2) +
                (2θ-1)*l2sq(fe,next_u-u)+(2ϑ-1)*(next_s-scalar)^2
            W = 2k*dot(load,Q)
            @test abs(next_s-scalar+k*γ*Σ-k*β*dot(g,Q)) < 1e-12
            @test abs(l2sq(fe,next_u)+next_s^2-l2sq(fe,u)-scalar^2+D-W) < 1e-11
            push!(states,(;u=next_u,s=next_s,Q,Σ,D,W,p=sol[pressure_dofs]/k))
            older,u,scalar = u,next_u,next_s
        end
        states
    end

    for load in (nothing,zero(force),force)
        expected = endpoint_reference(isnothing(load) ? zero(force) : load)
        for method in (:elimination,:endpoint,:coupled)
            steps = Int[]
            load_intervals = Tuple{Float64,Float64}[]
            load_snapshot = isnothing(load) ? nothing : copy(load)
            average_load = if !isnothing(load)
                (a,b)->begin
                    push!(load_intervals,(a,b))
                    load
                end
            end
            function observe(n,t,u,s,Q,Σ,D)
                push!(steps,n)
                e = expected[n]
                @test t == nodes[n+1]
                @test sqrt(l2sq(fe,u-e.u)) < 1e-11
                @test sqrt(l2sq(fe,Q-e.Q)) < 1e-11
                @test abs(s-e.s) < 1e-12
                @test abs(Σ-e.Σ) < 1e-12
                @test abs(D-e.D) < 1e-11
                @test norm(B*u,Inf) < 1e-12 && norm(B*Q,Inf) < 1e-12
            end
            function observe_pressure(n,a,b,p)
                @test (a,b) == (nodes[n],nodes[n+1])
                err = pressure(fe,p-expected[n].p)
                @test sqrt(sum(∫(err*err)*fe.dx)) < 1e-10
            end
            r = evolve(fe,parents;ν,γ,layer_end,method,subdivisions=2,average_load,observe,observe_pressure)
            @test steps == collect(1:length(nodes)-1)
            @test max(r.eta_E,r.eta_C) < 1e-11
            @test r.s ≈ last(expected).s
            @test abs(r.work-sum(e.W for e in expected)) < 1e-11
            @test r.sum_D ≈ sum(e.D for e in expected)
            @test load == load_snapshot
            if !isnothing(load)
                @test load_intervals == collect(zip(nodes[1:end-1],nodes[2:end]))
            end
        end
    end

    # The minimum cutoff is two steps, even when no node is in (0,t_*].
    # Moving the cutoff exactly onto the next node must include that step.
    for cutoff in (eps(last(nodes)),nodes[3],prevfloat(nodes[4]),nodes[4])
        expected = endpoint_reference(zero(force),cutoff)
        function capture(n,t,u,s,Q,Σ,D)
            target = expected[n]
            @test sqrt(l2sq(fe,u-target.u)) < 1e-11
            @test abs(s-target.s) < 1e-12
            @test sqrt(l2sq(fe,Q-target.Q)) < 1e-11
            @test abs(Σ-target.Σ) < 1e-12
        end
        for method in (:elimination,:endpoint,:coupled)
            run = evolve(fe,nodes; ν,γ,layer_end=cutoff,method,observe=capture)
            @test max(run.eta_E,run.eta_C,run.Gplus) < 1e-11
        end
    end

    tclose = [0.0,0.1,0.2,0.3,0.401,0.504,0.608]
    fast = evolve(fe,tclose;method=:endpoint,reuse_fraction=0.08)
    direct = evolve(fe,tclose;method=:endpoint)
    @test sqrt(l2sq(fe,fast.u-direct.u)) < 1e-11
    @test abs(fast.s-direct.s) < 1e-12
end

@testset "Pure-gradient force changes the physical pressure" for pair in (:TH,:MINI)
    fe = discretize(polygon_mesh(3),sample_velocity;pair)
    times = [0.0,1/16,3/16,1/4]
    grad = assemble_velocity_load(fe,x->VectorValue(1.0,-2.0))
    raw = CellField(x->x[1]-2x[2],fe.Ω)
    area = sum(∫(1)*fe.dx)
    phi = raw-sum(∫(raw)*fe.dx)/area
    force(a,b) = (a+b)/2*grad
    @test length(grad) == fe.nv && norm(grad)>0
    @test abs(dot(grad,fe.u)) < 1e-12

    for method in (:elimination,:endpoint,:coupled)
        function trace(load)
            history = Vector{Float64}[]
            r = evolve(fe,times;method,subdivisions=2,average_load=load,
                       observe_pressure=(n,a,b,p)->push!(history,p))
            @test length(history) == 6
            @test max(r.eta_E,r.eta_C) < 1e-11
            r,history
        end
        plain,p = trace(nothing)
        shifted,q = trace(force)
        @test sqrt(l2sq(fe,plain.u-shifted.u)) < 1e-11
        @test abs(plain.s-shifted.s) < 1e-12
        @test abs(plain.work-shifted.work) < 1e-12
        integral = zero(first(p))
        nodes = [0.0,1/32,1/16,1/8,3/16,7/32,1/4]
        for n in eachindex(p)
            a,b = nodes[n],nodes[n+1]
            err = pressure(fe,q[n]-p[n])-(a+b)/2*phi
            @test sqrt(sum(∫(err*err)*fe.dx)) < 1e-10
            integral .+= (b-a) .* (q[n]-p[n])
            err = pressure(fe,integral)-b^2/2*phi
            @test sqrt(sum(∫(err*err)*fe.dx)) < 1e-10
        end
    end
end

@testset "Manufactured forced solution and energy" for pair in (:TH,:MINI)
    projected = discretize(polygon_mesh(3),sample_velocity;pair)
    z = 4*projected.u/sqrt(l2sq(projected,projected.u))
    fe = merge(projected,(;u=zero(z)))
    Z = velocity(fe,z)
    adv = GradedCNSAV.rt_project(fe.rt,Z)
    g = assemble_vector(v->∫((adv⋅∇(Z))⋅v)*fe.dx,fe.V)
    @test norm(g)>0
    @test abs(dot(g,z)) < 1e-12
    Mz,Kz = fe.mass*z,fe.stiff*z
    ν = 0.7
    t = [0.0,0.04,0.08,0.21,0.38]
    γ = 1.25
    # The exact nodal velocity is (t-t₁)₊ z. Both Oseen advectors
    # vanish, and on the remaining intervals the extrapolation is exact.
    amplitude(time) = max(0.0,time-t[2])
    expected = NamedTuple[]
    scalar = 1.0
    for n in 1:length(t)-1
        a,b = t[n],t[n+1]
        k = b-a
        θ = n ≤ 2 ? 1.0 : 0.5
        y = n ≤ 2 ? 0.0 : amplitude((a+b)/2)
        β = exp(γ*(n ≤ 2 ? b : (a+b)/2))
        Σ = scalar/(1+θ*k*γ)
        next_s = scalar-k*γ*Σ
        new,old = amplitude(b),amplitude(a)
        qv = θ*new+(1-θ)*old
        load = (new-old)/k*Mz+ν*qv*Kz+β*Σ*y^2*g
        D = 2k*(ν*qv^2*dot(z,Kz)+γ*Σ^2)+(2θ-1)*((new-old)^2*dot(z,Mz)+(next_s-scalar)^2)
        push!(expected,(;s=next_s,Σ,u=new*z,Q=qv*z,work=2k*qv*dot(load,z),D,load))
        scalar = next_s
    end
    for method in (:elimination,:endpoint,:coupled)
        observed = Int[]
        function observe(n,b,u,s,Q,Σ,D)
            push!(observed,n)
            e = expected[n]
            @test sqrt(l2sq(fe,u-e.u)) < 1e-11
            @test sqrt(l2sq(fe,Q-e.Q)) < 1e-11
            @test abs(s-e.s) < 1e-12
            @test abs(Σ-e.Σ) < 1e-12
            @test D ≥ 0 && abs(D-e.D) < 1e-11
        end
        load(a,b) = expected[findfirst(==(b),t)-1].load
        r = evolve(fe,t;ν,γ,method,average_load=load,observe)
        @test observed == collect(1:length(t)-1)
        @test r.work ≈ sum(e.work for e in expected)
        @test r.sum_D ≈ sum(e.D for e in expected)
        @test r.Gplus > 0
        @test max(r.eta_E,r.eta_C) < 1e-11
    end
end

@testset "Exponentially scaled Schur solve" begin
    for (γ,ga,gd) in ((400.0,0.3,0.5),(390.0,0.0,1e-20),(350.0,-0.2,1e12))
        c,d,β,s = 0.25,0.20,exp(γ),0.25
        Σ,w,βΣ = GradedCNSAV.stage_coefficients(s,c,d,γ,β,ga,gd)
        ref = (s+big(d)*β*ga)/(1+big(d)*γ+big(c)*d*big(β)^2*gd)
        @test Σ ≈ Float64(ref) rtol=1e-13 atol=nextfloat(0.0)
        @test w ≈ Float64(big(c)*β*ref) rtol=1e-13
        @test βΣ ≈ Float64(big(β)*ref) rtol=1e-13
    end
end

include("rt_projection.jl")
include("weighted_energy.jl")
