using Gridap, LinearAlgebra, Test
using Gridap.CellData: get_normal_vector, jump
using Gridap.Geometry: UnstructuredDiscreteModel, UnstructuredGrid

@testset "Solenoidal Raviart–Thomas projection" begin
    # The affine image is a parallelogram with oblique boundary edges.
    model = simplexify(CartesianDiscreteModel((0, 1, 0, 1), (2, 3);
                       map=x -> Point(2x[1] + 0.4x[2], 0.3x[1] + x[2])))
    Ω = Triangulation(model)
    dx = Measure(Ω, 8)
    projector = GradedCNSAV.rt_projector(Ω, dx)

    # Independent reference using conforming RT₁ degrees of freedom and the
    # full discontinuous affine divergence constraints.
    V = TestFESpace(model, ReferenceFE(raviart_thomas, Float64, 1);
                    conformity=:Hdiv, dirichlet_tags="boundary")
    P = TestFESpace(model, ReferenceFE(lagrangian, Float64, 1);
                    conformity=:L2, constraint=:zeromean)
    X = MultiFieldFESpace([V, P])
    a((u, p), (v, q)) = ∫(u ⋅ v - p * (∇ ⋅ v) - q * (∇ ⋅ u)) * dx
    y = CellField(x -> VectorValue(x[1]^3 + x[2], x[1] * x[2]^2), Ω)
    l((v, q),) = ∫(v ⋅ y) * dx
    expected, _ = solve(AffineFEOperator(a, l, X, X))
    u = GradedCNSAV.rt_project(projector, y)
    l2(v) = sqrt(sum(∫(v ⋅ v) * dx))
    Γ = BoundaryTriangulation(model)
    dΓ = Measure(Γ, 6)
    un = u ⋅ get_normal_vector(Γ)
    divu = ∇ ⋅ u
    Λ = SkeletonTriangulation(model)
    dΛ = Measure(Λ, 6)
    normal_jump = jump(u ⋅ get_normal_vector(Λ))
    @test l2(u) > 0.1
    @test l2(u - expected) < 2e-12
    @test sum(∫(divu * divu) * dx) < 1e-24
    @test sum(∫(un * un) * dΓ) < 1e-24
    @test sum(∫(normal_jump * normal_jump) * dΛ) < 1e-24
    @test abs(sum(∫((u - y) ⋅ u) * dx)) < 1e-13
    @test abs(sum(∫((u ⋅ ∇(y)) ⋅ y) * dx)) < 2e-12
    @test l2(GradedCNSAV.rt_project(projector, u) - u) < 2e-12
    ∇p = CellField(x -> VectorValue(2x[1] + x[2], x[1]), Ω)
    @test l2(GradedCNSAV.rt_project(projector, ∇p)) < 2e-12

    quads = Triangulation(CartesianDiscreteModel((0, 1, 0, 1), (2, 2)))
    @test_throws ArgumentError GradedCNSAV.rt_projector(quads, Measure(quads, 8))

    # A single triangle has no free zero-trace stream degrees of freedom.
    triangle = UnstructuredDiscreteModel(
        UnstructuredGrid(ReferenceFE(TRI, lagrangian, Float64, 1)))
    Ω₁ = Triangulation(triangle)
    dx₁ = Measure(Ω₁, 6)
    projector₁ = GradedCNSAV.rt_projector(Ω₁, dx₁)
    y₁ = CellField(x -> VectorValue(x[1], -x[2]), Ω₁)
    u₁ = GradedCNSAV.rt_project(projector₁, y₁)
    @test iszero(sum(∫(u₁ ⋅ u₁) * dx₁))
end
