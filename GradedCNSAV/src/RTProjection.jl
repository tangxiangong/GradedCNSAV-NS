using Gridap.Geometry: FaceLabeling, get_active_model, get_grid, get_grid_topology, get_reffes
using Gridap.ReferenceFEs: TRI, get_order, get_polytope

const STREAM_ROTATION = TensorValue(0.0, -1.0, 1.0, 0.0)
stream_curl(ψ) = STREAM_ROTATION ⋅ ∇(ψ)

"""
    rt_projector(Ω, dx)

Cache the stream stiffness factor for projection onto the solenoidal
RT₁ space with zero normal trace. Supply the full triangulation of a
simply connected polygon, with affine triangles and a measure `dx`
that integrates products of the input field and linear stream curls.
Nontriangular or higher-order geometry raises `ArgumentError`.
"""
function rt_projector(Ω, dx)
    model = get_active_model(Ω)
    all(reffe -> get_polytope(reffe) == TRI && get_order(reffe) == 1,
        get_reffes(get_grid(model))) ||
        throw(ArgumentError("the solenoidal RT₁ projection requires affine triangles"))

    # Use the full geometric boundary, including vertices, independently of
    # the physical tags attached to the input mesh.
    labels = FaceLabeling(get_grid_topology(model))
    streams = TestFESpace(Ω, ReferenceFE(lagrangian, Float64, 2);
                          conformity=:H1, labels, dirichlet_tags="boundary")
    stiffness = assemble_matrix((ψ, ϕ) -> ∫(∇(ψ) ⋅ ∇(ϕ)) * dx, streams, streams)
    factor = num_free_dofs(streams) == 0 ? nothing : cholesky(Symmetric(stiffness))
    (; streams, dx, factor)
end

"""
    rt_project(projector, y)

Return the Gridap vector field of the solenoidal RT₁ mass projection of
`y` on the mesh of `projector`. Its normal trace vanishes on the domain
boundary. The discrete inner products use the supplied quadrature.
"""
function rt_project(projector, y)
    (; streams, dx, factor) = projector
    if isnothing(factor)
        return stream_curl(FEFunction(streams, Float64[]))
    end
    rhs = assemble_vector(ϕ -> ∫(stream_curl(ϕ) ⋅ y) * dx, streams)
    stream_curl(FEFunction(streams, factor \ rhs))
end
