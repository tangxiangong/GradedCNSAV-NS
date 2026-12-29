# From this directory, run the three studies in sequence.
# julia --startup-file=no --project=. experiments.jl temporal
# julia --startup-file=no --project=. experiments.jl independent
# julia --startup-file=no --project=. experiments.jl alternate
using GradedCNSAV, Gridap, LinearAlgebra

const PAIRED_SPACES = (:TH,:MINI)
const TRIAL_STEPS = (8,16,32,64,128,256)
const REFERENCE_STEPS = (512,1024,2048,4096)
const REFERENCE_TOLERANCE = 0.05
const END_TIME = 1.0
const DOMAIN_DETERMINANT = 8.0*4.0-1.6*1.2
const FIRST_HAT = (1/8,3/8,6/8)
const SECOND_HAT = (2/8,5/8,7/8)

function domain_mesh(m)
    m > 0 && m % 8 == 0 || throw(ArgumentError("m must be a positive multiple of eight"))
    simplexify(CartesianDiscreteModel((0,1,0,1),(m,m);
               map=x->Point(8x[1]+1.6x[2],1.2x[1]+4x[2])))
end

function hat_and_derivative(x,a,b,c)
    if x ≤ a || x ≥ c
        return 0.0,0.0
    elseif x < b
        slope = inv(b-a)
        return (x-a)*slope,slope
    else
        slope = inv(c-b)
        return (c-x)*slope,-slope
    end
end

function rough_velocity(x)
    ξ = (4x[1]-1.6x[2])/DOMAIN_DETERMINANT
    η = (-1.2x[1]+8x[2])/DOMAIN_DETERMINANT
    hξ,dhξ = hat_and_derivative(ξ,FIRST_HAT...)
    hη,dhη = hat_and_derivative(η,SECOND_HAT...)
    a,b = dhξ*hη,hξ*dhη
    VectorValue(-1.6a+8b,-4a+1.2b)/DOMAIN_DETERMINANT
end

function squared_initial_norm()
    area_square(a,b,c) = (c-a)/3
    derivative_square(a,b,c) = inv(b-a)+inv(c-b)
    ((1.6^2+4^2)*derivative_square(FIRST_HAT...)*area_square(SECOND_HAT...) +
     (8^2+1.2^2)*area_square(FIRST_HAT...)*derivative_square(SECOND_HAT...))/DOMAIN_DETERMINANT
end

function experiment_space(pair,m)
    fe = discretize(domain_mesh(m),rough_velocity;pair,initial_degree=8)
    field = CellField(rough_velocity,fe.Ω)
    integrated = sum(∫(field⋅field)*fe.dx)
    @assert isapprox(integrated,squared_initial_norm();rtol=2e-13)
    @assert l2sq(fe,fe.u) ≤ integrated+2e-13
    @assert norm(fe.mixed[fe.nv+1:end,1:fe.nv]*fe.u,Inf) ≤ 2e-12
    fe
end

function run_temporal_case(fe,pair,m,κ,N)
    t = graded_grid(N,κ;T=END_TIME)
    steps = diff(t)
    largest_weighted_H1 = integrated_H1 = integrated_weighted_H1 = 0.0
    function observe(n,tn,u,s,Q,Σ,D)
        H1_sq = dot(u,fe.stiff,u)
        largest_weighted_H1 = max(largest_weighted_H1,sqrt(tn*H1_sq))
        integrated_H1 += steps[n]*H1_sq
        integrated_weighted_H1 += steps[n]*tn*H1_sq
    end
    r = evolve(fe,t;method=:endpoint,observe)
    @assert all(isfinite,r.u) &&
            all(isfinite,(r.s,r.tau,r.eta_E,r.eta_C,r.Gplus,r.work,r.sum_D,
                          largest_weighted_H1,integrated_H1,integrated_weighted_H1))
    @assert max(r.eta_E,r.eta_C) ≤ 1e-10
    sav_error = abs(r.s-exp(-END_TIME))
    println("pair=",pair," m=",m," κ=",κ," N=",N," τ=",r.tau,
            " |S_N-exp(-T)|=",sav_error," step_balance=",r.eta_E)
    flush(stdout)
    (;N,tau=r.tau,delta=steps[1],r.u,sav_error,r.eta_E,r.eta_C,r.Gplus,
      max_sqrt_t_H1=largest_weighted_H1,sum_k_H1_sq=integrated_H1,
      sum_kt_H1_sq=integrated_weighted_H1,r.work,r.sum_D)
end

mass_distance(fe,u,v) = sqrt(l2sq(fe,u-v))

function reference_changes(fe,references,fine_trial)
    best = last(references)
    finest_error = mass_distance(fe,fine_trial.u,best.u)
    changes = [mass_distance(fe,a.u,b.u) for (a,b) in zip(references,references[2:end])]
    ratios = [finest_error > 0 ? change/finest_error : Inf for change in changes]
    finest_error,changes,ratios
end

function write_table(path,header,rows)
    directory = dirname(path)
    mkpath(directory)
    temporary,io = mktemp(directory)
    try
        println(io,header)
        for row in rows
            println(io,join(row,','))
        end
        close(io)
        mv(temporary,path;force=true)
    finally
        isopen(io) && close(io)
        isfile(temporary) && rm(temporary)
    end
end

function archive_group!(rows,checks,fe,pair,m,κ,trials,references)
    best = last(references)
    _,changes,ratios = reference_changes(fe,references,last(trials))
    for i in eachindex(changes)
        push!(checks,(pair,m,κ,references[i].N,references[i+1].N,
                      changes[i],ratios[i],ratios[i] < REFERENCE_TOLERANCE))
    end
    previous = nothing
    for run in trials
        error = mass_distance(fe,run.u,best.u)
        @assert error > 0
        velocity_order,sav_order = "",""
        if !isnothing(previous)
            step_ratio = log(previous.tau/run.tau)
            velocity_order = log(previous.error/error)/step_ratio
            if previous.sav_error > 0 && run.sav_error > 0
                sav_order = log(previous.sav_error/run.sav_error)/step_ratio
            end
        end
        push!(rows,(pair,m,κ,run.N,run.tau,run.delta,best.N,error,velocity_order,
                    run.sav_error,sav_order,run.eta_E,run.eta_C,run.Gplus,run.max_sqrt_t_H1,
                    run.sum_k_H1_sq,run.sum_kt_H1_sq,run.work,run.sum_D))
        previous = (;run.tau,error,run.sav_error)
    end
    println("pair=",pair," m=",m," raw reference N=",best.N,
            " successive changes relative to finest trial error=",ratios)
    flush(stdout)
end

function temporal_study(name,m,κ,trial_steps; directory=joinpath(@__DIR__,"results"))
    rows,checks = Tuple[],Tuple[]
    data_path = joinpath(directory,name*".csv")
    check_path = joinpath(directory,name*"_references.csv")
    for pair in PAIRED_SPACES
        fe = experiment_space(pair,m)
        run(N) = run_temporal_case(fe,pair,m,κ,N)
        trials = [run(N) for N in trial_steps]
        references = [run(N) for N in REFERENCE_STEPS[1:3]]
        _,_,ratios = reference_changes(fe,references,last(trials))
        # The last two reference differences must be small compared with the
        # finest trial error. Archive every ratio even if the cap is reached.
        if any(r->r≥REFERENCE_TOLERANCE,ratios[end-1:end])
            push!(references,run(last(REFERENCE_STEPS)))
        end
        archive_group!(rows,checks,fe,pair,m,κ,trials,references)
        write_table(data_path,
            "pair,m,kappa,N,tau,delta,N_ref,velocity_error,velocity_order,sav_error,sav_order,eta_E,eta_C,Gplus,max_sqrt_t_H1,sum_k_H1_sq,sum_kt_H1_sq,work,sum_D",
            rows)
        write_table(check_path,
            "pair,m,kappa,N_coarse,N_fine,velocity_change,ratio_to_finest_error,below_five_percent",
            checks)
    end
    println(data_path)
    println(check_path)
end

if abspath(PROGRAM_FILE)==@__FILE__
    BLAS.set_num_threads(1)
    directory = get(ENV,"CNSAV_RESULTS",joinpath(@__DIR__,"results"))
    if ARGS == ["temporal"] || isempty(ARGS)
        temporal_study("temporal",8,5.0,TRIAL_STEPS;directory)
    elseif ARGS == ["independent"]
        temporal_study("independent",16,5.0,TRIAL_STEPS;directory)
    elseif ARGS == ["alternate"]
        temporal_study("alternate",8,1/(1-0.76),TRIAL_STEPS;directory)
    else
        error("Usage: julia --project=. experiments.jl [temporal|independent|alternate]")
    end
end
