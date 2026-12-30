import CNSAV.ProjectedEquation
import CNSAV.WeakRegularity

/-! Projected and primitive Navier–Stokes equations for the same solution, through the final observation time. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {T R U A : ℝ} {x : Velocity Ω} {f : ℝ → Velocity Ω}
    {K : Velocity Ω →L[ℝ] Velocity Ω}

/-- The strong equations at positive times, including the endpoint.
The pressure is normalized separately at each such time. -/
structure PhysicalSolution (x : Velocity Ω) (T : ℝ) (f : ℝ → Velocity Ω) : Prop
    extends Solution x T f where
  /-- All weighted positive-time derivatives of this same velocity. -/
  smoothing : RegularTrajectory T f
  /-- Energy-class solution with time derivative in the solenoidal dual. -/
  weak : WeakSolution x T f
  /-- Uniqueness in the full continuous weak class. -/
  unique_weak : ∀ g, WeakSolution x T g → EqOn f g (Icc 0 T)
  /-- Exact energy identity with the rough mass trace at the initial time. -/
  dissipation : ∀ t ∈ Icc 0 T, IntegrableOn (fun s => ‖grad Ω (f s)‖^2) (Ioc 0 t) ∧
    ‖f t‖^2+2*(∫ s in Ioc 0 t, ‖grad Ω (f s)‖^2)=‖x‖^2
  /-- Projected Laplacian with the sign convention of the continuous operator. -/
  projected : ∀ s ∈ Ioc 0 T, HasDerivAt f
    (stokes Ω (f s)-helm Ω (advect Ω (f s) (f s))) s
  /-- Unique recovery of the mean-zero pressure in H¹. -/
  pressure : ∀ s ∈ Ioc 0 T, ∃! p, p ∈ (Domain.pressure Ω).space ∧
    deriv f s+advect Ω (f s) (f s)-laplace Ω (f s)+gradQ Ω p=0
  /-- Pointwise kinetic energy balance, without a derivative at zero. -/
  kinetic : ∀ s ∈ Ioc 0 T, HasDerivAt (fun t => ‖f t‖^2) (-2*‖grad Ω (f s)‖^2) s

/-- Use an open positive-time interval containing the terminal point
to verify all the equations on the requested closed time span. -/
theorem Solution.physical (a : Solution x U f) (hg : RegularTrajectory U f)
    (hs : strong Ω ≤ bounded Ω) (hx : x ∈ free Ω) (hT : 0 < T) (ht : T < U) :
    PhysicalSolution x T f := by
  have hi {s : ℝ} (h : s ∈ Ioc 0 T) : s ∈ Ioo 0 U := ⟨h.1,h.2.trans_lt ht⟩
  have hv : Solution x T f := ⟨a.continuous.mono (Icc_subset_Icc_right ht.le),a.initial,
    fun _ h => a.regular _ (Ioo_subset_Ioc_self (hi h)),
    fun _ h => a.incompressible _ (Ioo_subset_Ioc_self (hi h)),
    fun _ h => a.equation _ (hi (Ioo_subset_Ioc_self h))⟩
  have hreg : RegularTrajectory T f := by
    intro j
    obtain ⟨R,hr,h⟩ := hg j
    exact ⟨R,hr,fun s h' => h s (Ioo_subset_Ioc_self (hi h'))⟩
  have hw := hv.weak hreg hs hT hx
  refine ⟨hv,hreg,hw,fun _ k => hw.unique k,fun _ h => hw.energy h,
    fun _ h => a.projected (hi h),?_,fun _ h => a.kinetic hs (hi h)⟩
  intro s h
  obtain ⟨y,hy,p,hp,he⟩ := a.momentum (hi h)
  rw [hy.deriv]
  refine ⟨p,⟨hp,he⟩,?_⟩
  rintro q ⟨hq,hqe⟩
  have H : gradQ Ω q=gradQ Ω p := add_left_cancel (hqe.trans he.symm)
  exact (mean_poincare (Ω := Ω) le_rfl).unique hq hp fun _ _ => by rw [H]

/-- The trajectory on a longer finite interval supplies both the
primitive equations and the exact trajectory used in the spatial comparison.
All bounds are selected without any discretization. -/
theorem ContinuousTheory.physical (a : ContinuousTheory Ω) (hs : strong Ω ≤ bounded Ω)
    (pc : Poincare Ω A) (sol : ∀ x, Stokes x (K x))
    (hx : x ∈ free Ω) (ht : 0 < T) :
    ∃ f, PhysicalSolution x T f ∧ ∃ R : ℝ, 0 < R ∧ Exact (fields hs) K (helm Ω) x T R f := by
  have h₁ : T < T+1 := lt_add_one _
  obtain ⟨f,hf,hg,R,hr,h⟩ := a.exact hs (trace_density Ω) pc sol hx (ht.trans h₁)
  have b := hf.physical hg hs hx ht h₁
  exact ⟨f,b,R,hr,ht,h.datum,b.toSolution.motion hs (trace_density Ω) pc sol hx,
    fun s h' => h.strong s ⟨h'.1,h'.2.trans h₁.le⟩⟩

end CNSAV.Domain
