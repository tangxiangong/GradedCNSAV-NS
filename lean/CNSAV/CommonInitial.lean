import CNSAV.PhysicalSmoothing

/-! Uniform smoothing and a common initial interval from the continuous equation and fixed-datum approximation. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {hs : strong Ω ≤ bounded Ω} {L : ℝ} {b₀ : ℝ → ℝ}
open LocalLoad

/-- A single modulus of initial smallness works simultaneously for
all spatial realizations and for the continuous solution. Its positivity
and the continuum bound hold before selecting any level. -/
theorem ClassicalEstimates.smoothing (a : ClassicalEstimates Ω κ r C)
    (b : FamilyBounds B κ β C M A) (hr : r ∈ Ioo (0:ℝ) (1/2))
    (hR : 0 < R) (ex : Exact (fields hs) K (helm Ω) x T R f)
    {C' : ℝ} (st : StrongBounds Ω r C') :
    ∃ b₀ : ℝ → ℝ, (∀ δ, 0 < δ → 0 < b₀ δ ∧
      ∀ s ∈ Ioc 0 T, s ≤ b₀ δ → Real.sqrt s*(normAt 0 (f s)+‖grad Ω (f s)‖) ≤ δ) ∧
      ∀ (e : Element) (l : Level Ω A e), l.Analysis K r →
        l.Smoothing x f T (meshCost r A B.b) b₀ := by
  let L := meshCost r A B.b
  let m₀ := modulus (fields hs) (helm Ω) (core Ω Plane) A r B.b x
  have fe := st.fields_estimates (trace_density Ω) hr
  choose! b₁ hp hsmall using fun (δ : ℝ) (hδ : 0 < δ) =>
    continuous_small fe ex.time hR ex.motion.cont ex.strong hδ
  refine ⟨fun δ => min (b₁ δ) (initialTime L (‖x‖^2) δ m₀),?_,?_⟩
  · intro δ hδ
    have hL : 1 ≤ L := meshCost_one _ _ _
    exact ⟨lt_min (hp δ hδ) (initialTime_pos hL hδ _ _),
      fun s h hb => hsmall δ hδ s h (le_min_iff.mp hb).1⟩
  intro e l m
  have p := a.polygon b hr l.boundedness
  have sp := (m.mesh.fractional p l.scheme m.pressure).toVelocityEstimates
  have gr := green l.boundedness (trace_density Ω) (a.one.trans b.lower)
  have app := m.mesh.approximable p l.scheme m.pressure m.tests gr ex.datum
  have init := projected_budget l.space.mass.subtypeₗᵢ x
  have bounds (w : MixedPath l x) (j : ℕ) := (w.flow.regularity sp.products init (j+1) T).1
  constructor
  · exact bounds
  · exact fun w j => w.derivative_energy ex.time j (bounds w j)
  · exact ⟨fun s ht => hs (ex.strong s ht).1,
      fun v => ⟨l.scheme.bounded v,l.scheme.flux.bounded v⟩⟩
  · intro w j s ht
    obtain ⟨h₁,h₂,h₃⟩ := w.all_orders a b m j s ht
    exact ⟨h₁,h₂,h₃,w.maximal a b m j s ht⟩
  · intro w s ht
    rw [(w.flow.ode s).deriv]
    exact sp.dual_derivative w.flow init ht
  · intro δ hδ
    refine ⟨lt_min (hp δ hδ) (initialTime_pos sp.one hδ _ _),?_⟩
    intro w s hw hb
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hb
    exact ⟨hsmall δ hδ s hw h₁,semidiscrete_small sp init app w.flow hδ hw.1 h₂⟩

end CNSAV.Domain
