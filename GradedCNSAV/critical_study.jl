# Run from this directory with julia --startup-file=no --project=. critical_study.jl.
include("experiments.jl")
using Gridap.CellData: Interpolable
using Gridap.Geometry: get_cell_coordinates
using Gridap.ReferenceFEs: Quadrature, get_coordinates, get_weights

const CRITICAL_MESHES = (8, 16, 32)
const CRITICAL_STEPS = (64, 128, 256)
const CRITICAL_KAPPA = 5.0
const CRITICAL_DEGREE = 12
const MIDPOINT_START = 1/8
const MIDPOINT_SUBSTEPS = (8, 16)
# A fixed physical cutoff giving an asymptotic Oseen fraction of 1/16.
const SHORT_LAYER_END = END_TIME * (1/16)^CRITICAL_KAPPA

parameter_coordinates(x) =
    ((4x[1] - 1.6x[2]) / DOMAIN_DETERMINANT,
     (-1.2x[1] + 8x[2]) / DOMAIN_DETERMINANT)

# K_j has sides ξ=h, η=0 and ξ+η=2h, with h=2^{-j}. Compute the
# derivative of λ₁λ₂λ₃(λ₁−λ₂)(λ₂−λ₃)(λ₃−λ₁) at (r,s)=(λ₂,λ₃).
function stream_velocity(r, s, h)
    a, b, c = 1 - r - s, r, s
    ab, bc, ca = a - b, b - c, c - a
    base, alternating = a * b * c, ab * bc * ca
    pa = b * c * alternating + base * bc * (ca - ab)
    pb = a * c * alternating + base * ca * (ab - bc)
    pc = a * b * alternating + base * ab * (bc - ca)
    dξ, dη = pb - pa, pc - pa
    VectorValue(-1.6dξ + 8dη, -4dξ + 1.2dη) / (h * DOMAIN_DETERMINANT)
end

function critical_velocity(levels, normalization)
    function initial(x)
        ξ, η = parameter_coordinates(x)
        background = rough_velocity(x)
        for j in 1:levels
            h = exp2(-j)
            r, s = ξ / h - 1, η / h
            if r > 0 && s > 0 && r + s < 1
                return background + (normalization / j) * stream_velocity(r, s, h)
            end
        end
        background
    end
end

function reference_triangle_rule()
    rule = Quadrature(TRI, CRITICAL_DEGREE)
    collect(zip(get_coordinates(rule), get_weights(rule)))
end

function critical_normalization(rule)
    h = 0.5
    norm_sq = h^2 * DOMAIN_DETERMINANT * sum(rule) do ((r, s), weight)
        v = stream_velocity(r, s, h)
        weight * dot(v, v)
    end
    # Integrating each monomial r^a s^b as a!b!/(a+b+2)! gives this value.
    @assert isapprox(norm_sq, 83 / 3908520; rtol=2e-13)
    inv(sqrt(norm_sq))
end

# At m=2^k the first omitted support K_{k+1} lies within the
# corner element, while all retained jump interfaces lie on mesh edges.
function verify_geometry(Ω, m)
    coords = get_cell_coordinates(Ω)
    h = inv(m)
    parameter_vertices = [parameter_coordinates.(coords[i]) for i in 1:3]
    function has_cell(vertices)
        any(cell -> all(v -> any(p -> hypot(p[1]-v[1], p[2]-v[2]) < 1e-14, cell),
                        vertices), parameter_vertices)
    end
    @assert has_cell(((0.0, 0.0), (h, 0.0), (0.0, h)))
    @assert has_cell(((h, 0.0), (2h, 0.0), (h, h)))
end

function omitted_moment(rule, m)
    h = inv(2m)
    moments = Float64[]
    # The restrictions of both velocity spaces are spanned by these
    # vector monomials in coordinates scaled to the coarse corner cell.
    for component in 1:2, a in 0:3, b in 0:(3-a)
        moment = h^2 * DOMAIN_DETERMINANT * sum(rule) do ((r, s), weight)
            weight * stream_velocity(r, s, h)[component] * ((1 + r) / 2)^a * (s / 2)^b
        end
        push!(moments, abs(moment))
    end
    maximum(moments)
end

function critical_space(pair, m, rule, normalization)
    levels = trailing_zeros(m)
    @assert m == 2^levels
    initial = critical_velocity(levels, normalization)
    fe = discretize(domain_mesh(m), initial; pair, initial_degree=CRITICAL_DEGREE,
                    corrections=1)
    verify_geometry(fe.Ω, m)
    y = CellField(initial, fe.Ω)
    retained_sq = sum(∫(y ⋅ y) * Measure(fe.Ω, CRITICAL_DEGREE))
    projected_sq = l2sq(fe, fe.u)
    tail_sq = pi^2 / 6 - sum(j -> inv(j^2), 1:levels)
    omitted = omitted_moment(rule, m)
    divergence = norm(fe.mixed[fe.nv+1:end, 1:fe.nv] * fe.u, Inf)
    @assert 0 < projected_sq ≤ retained_sq + 1e-12
    @assert omitted < 1e-14 && divergence < 1e-12
    (; fe, projection=(pair, m, levels, normalization, retained_sq, tail_sq, projected_sq,
                       omitted, divergence))
end

function critical_comparison_space()
    model = domain_mesh(last(CRITICAL_MESHES))
    V = TestFESpace(model, ReferenceFE(lagrangian, VectorValue{2,Float64}, 3);
                    conformity=:H1, dirichlet_tags="boundary")
    dx = Measure(Triangulation(model), 6)
    mass = assemble_matrix((u, v) -> ∫(u ⋅ v) * dx, V, V)
    (; V, mass)
end

function critical_comparison_field(space, fe, u)
    field = Interpolable(velocity(fe, u))
    get_free_dof_values(interpolate_everywhere(field, space.V))
end

# Compare each computed stage with an endpoint of a separate finer
# trajectory at the physical midpoint of the same parent interval.
function midpoint_samples(fe, t, subdivisions)
    @assert iseven(subdivisions)
    samples = Vector{Float64}[]
    function sample(i, time, u, s, Q, Σ, D)
        if mod(i, subdivisions) == subdivisions ÷ 2
            n = length(samples) + 1
            @assert isapprox(time, (t[n]+t[n+1])/2; rtol=4eps(Float64))
            push!(samples, copy(u))
        end
    end
    run = evolve(fe, t; method=:endpoint, subdivisions, observe=sample, reuse_fraction=0.1)
    @assert max(run.eta_E, run.eta_C) ≤ 1e-10
    @assert length(samples) == length(t)-1
    samples
end

function gradient_distance(fe, t, a, b)
    @assert length(a) == length(b) == length(t)-1
    value = 0.0
    duration = 0.0
    for i in eachindex(a)
        weight = max(0.0, t[i+1]-max(t[i], MIDPOINT_START))
        difference = a[i] - b[i]
        value += weight * dot(difference, fe.stiff*difference)
        duration += weight
    end
    @assert isapprox(duration, last(t)-MIDPOINT_START; rtol=16eps(Float64))
    sqrt(value)
end

function temporal_differences(fe, run, previous)
    sav_error = abs(run.s - exp(-END_TIME))
    distance = isnothing(previous) ? nothing : mass_distance(fe, run.u, previous.u)
    nodal = if isnothing(previous)
        nothing
    else
        difference = run.u - previous.u
        sqrt(dot(difference, fe.stiff * difference))
    end
    order, nodal_order = "", ""
    if !isnothing(previous) && !isnothing(previous.distance)
        log_ratio = log(previous.tau / run.tau)
        order = log(previous.distance / distance) / log_ratio
        nodal_order = log(previous.nodal / nodal) / log_ratio
    end
    sav_order = isnothing(previous) || iszero(sav_error) || iszero(previous.sav_error) ? "" :
        log(previous.sav_error / sav_error) / log(previous.tau / run.tau)
    (; distance, order, nodal, nodal_order, sav_error, sav_order)
end

function short_layer_trials!(rows, fe, pair, m)
    previous = nothing
    for N in CRITICAL_STEPS
        t = graded_grid(N, CRITICAL_KAPPA; T=END_TIME)
        cutoff = max(2, searchsortedlast(t, SHORT_LAYER_END)-1)
        @assert cutoff < N && (cutoff == 2 || t[cutoff+1] ≤ SHORT_LAYER_END)
        @assert t[cutoff+2] > SHORT_LAYER_END
        run = evolve(fe, t; method=:endpoint, reuse_fraction=0.1, layer_end=SHORT_LAYER_END)
        @assert max(run.eta_E, run.eta_C) ≤ 1e-10 && run.Gplus == 0
        @assert isfinite(run.s) && all(isfinite, run.u)
        (; distance, order, nodal, nodal_order, sav_error, sav_order) = temporal_differences(fe, run, previous)
        push!(rows, (pair, m, CRITICAL_KAPPA, N, run.tau, t[2], SHORT_LAYER_END,
                     cutoff, t[cutoff+1], isnothing(distance) ? "" : distance, order,
                     isnothing(nodal) ? "" : nodal, nodal_order, sav_error, sav_order,
                     run.eta_E, run.eta_C))
        previous = (; run.u, run.tau, distance, nodal, sav_error)
        println(pair, " m=", m, " N=", N, " J=", cutoff, " short layer step difference=",
                distance, " gradient difference=", nodal, " |S−exp(-T)|=", sav_error)
        flush(stdout)
    end
end

function write_short_layer(directory, rows)
    write_table(joinpath(directory, "critical_short_layer.csv"),
        "pair,m,kappa,N,tau,delta,layer_end,J,t_J,velocity_change,velocity_change_order,nodal_gradient_change,nodal_gradient_order,sav_error,sav_order,eta_E,eta_C",
        rows)
end

function critical_study(directory)
    rule = reference_triangle_rule()
    normalization = critical_normalization(rule)
    comparison = critical_comparison_space()
    snapshots = Dict{Tuple{Symbol,Int,Int},Vector{Float64}}()
    time_rows, spatial_rows, projection_rows = Tuple[], Tuple[], Tuple[]
    stage_rows, short_rows = Tuple[], Tuple[]

    for pair in PAIRED_SPACES, m in CRITICAL_MESHES
        (; fe, projection) = critical_space(pair, m, rule, normalization)
        push!(projection_rows, projection)
        previous = nothing
        previous_gradient = nothing
        for N in CRITICAL_STEPS
            t = graded_grid(N, CRITICAL_KAPPA; T=END_TIME)
            stages = Vector{Float64}[]
            function observe(i, time, u, s, Q, Σ, D)
                m == first(CRITICAL_MESHES) && push!(stages, copy(Q))
                nothing
            end
            run = evolve(fe, t; method=:endpoint, reuse_fraction=0.1, observe)
            @assert max(run.eta_E, run.eta_C) ≤ 1e-10
            @assert all(isfinite, run.u)
            if m == first(CRITICAL_MESHES)
                coarse, fine = MIDPOINT_SUBSTEPS
                lower = midpoint_samples(fe, t, coarse)
                upper = midpoint_samples(fe, t, fine)
                gradient = gradient_distance(fe, t, stages, upper)
                change = gradient_distance(fe, t, lower, upper)
                @assert isfinite(gradient) && gradient > 0 && isfinite(change)
                grad_order = isnothing(previous_gradient) ? "" :
                    log(previous_gradient/gradient)/log(previous.tau/run.tau)
                push!(stage_rows, (pair, m, CRITICAL_KAPPA, N, run.tau, MIDPOINT_START,
                                   coarse, fine, gradient, grad_order, change, change/gradient))
                println(pair, " N=", N, " stage gradient=", gradient,
                        " order=", grad_order, " reference change ratio=", change/gradient)
                previous_gradient = gradient
            end
            (; distance, order, nodal, nodal_order, sav_error, sav_order) = temporal_differences(fe, run, previous)
            # Keep the per-N arrays only in the finest common continuous P3
            # space. Every velocity is represented exactly on the nested grid.
            field = critical_comparison_field(comparison, fe, run.u)
            @assert isapprox(l2sq(comparison, field), l2sq(fe, run.u); rtol=1e-10)
            snapshots[(pair, m, N)] = field
            push!(time_rows, (pair, m, CRITICAL_KAPPA, N, run.tau, t[2],
                              isnothing(distance) ? "" : distance, order,
                              isnothing(nodal) ? "" : nodal, nodal_order, sav_error, sav_order,
                              run.eta_E, run.eta_C))
            previous = (; run.u, run.tau, distance, nodal, sav_error)
            println(pair, " m=", m, " N=", N, " step difference=", distance, " gradient difference=", nodal, " |S−exp(-T)|=", sav_error)
            flush(stdout)
        end
        short_layer_trials!(short_rows, fe, pair, m)
    end

    for pair in PAIRED_SPACES
        previous_fields = nothing
        for N in CRITICAL_STEPS
            fields = [snapshots[(pair, m, N)] - snapshots[(pair, 2m, N)]
                      for m in CRITICAL_MESHES[1:end-1]]
            norms = [sqrt(l2sq(comparison, field)) for field in fields]
            for (i, m) in enumerate(CRITICAL_MESHES[1:end-1])
                change = isnothing(previous_fields) ? nothing :
                    mass_distance(comparison, fields[i], previous_fields[i])
                order = i == 1 ? "" : log2(norms[i-1] / norms[i])
                push!(spatial_rows, (pair, m, 2m, CRITICAL_KAPPA, N, norms[i], order,
                                     isnothing(change) ? "" : change,
                                     isnothing(change) ? "" : change / norms[i]))
            end
            previous_fields = fields
        end
    end

    write_short_layer(directory, short_rows)
    write_table(joinpath(directory, "critical_temporal.csv"),
        "pair,m,kappa,N,tau,delta,velocity_change,velocity_change_order,nodal_gradient_change,nodal_gradient_order,sav_error,sav_order,eta_E,eta_C", time_rows)
    write_table(joinpath(directory, "critical_spatial.csv"),
        "pair,m_coarse,m_fine,kappa,N,velocity_difference,spatial_difference_order,time_change,time_change_ratio",
        spatial_rows)
    write_table(joinpath(directory, "critical_projection.csv"),
        "pair,m,levels,normalization,retained_norm_sq,omitted_norm_sq,projected_norm_sq,max_omitted_moment,discrete_divergence",
        projection_rows)
    write_table(joinpath(directory, "critical_midpoint.csv"),
        "pair,m,kappa,N,tau,start,coarse_substeps,fine_substeps,gradient_error,gradient_order,reference_change,change_ratio",
        stage_rows)
end

if abspath(PROGRAM_FILE) == @__FILE__
    isempty(ARGS) || throw(ArgumentError("Usage: julia --project=. critical_study.jl"))
    BLAS.set_num_threads(1)
    critical_study(get(ENV, "CNSAV_RESULTS", joinpath(@__DIR__, "results")))
end
