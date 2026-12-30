import CNSAV.DerivativeEnergy

/-! Smoothing of all orders, the weak time derivative and a common small-time interval. -/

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

/-- The actual sum of both essential suprema and the gradient. -/
theorem Level.joint_eq (l : Level Ω A e) (v : l.space.mass) :
    l.joint v=normAt 0 (v : Velocity Ω)+normAt 0 (l.flux v)+‖grad Ω (v : Velocity Ω)‖ := by
  rw [l.scheme.joint]
  change _+_+_=_+_+‖(forms l.boundedness).grad (l.space.mass.subtypeₗᵢ v)‖
  rw [l.space.pair.gradient]
  rfl

/-- Estimates of the semidiscrete smoothing and initial smallness
lemmas. L and the function b₀ are uniform over the spatial levels. -/
structure Level.Smoothing (l : Level Ω A e) (x : Velocity Ω) (f : ℝ → Velocity Ω)
    (T L : ℝ) (b₀ : ℝ → ℝ) : Prop where
  /-- All lower derivatives in the mass norm and Dirichlet norm,
  including the integrated Stokes images and next derivatives. -/
  integral : ∀ (w : MixedPath l x) (j : ℕ), Flow.Bounds l.space.identify w.velocity (j+1) T
    (Flow.majorant L (‖x‖^2) (j+1))
  /-- Exact squared equation, supremum and both time integrals at each order. -/
  energy : ∀ (w : MixedPath l x) (j : ℕ),
    w.DerivativeEnergy T j (3*Flow.majorant L (‖x‖^2) (j+1))
  /-- The continuous field at positive time and both discrete fields
  have finite essential suprema. This also covers all discrete derivatives. -/
  bounded : (∀ s ∈ Ioc 0 T, f s ∈ Domain.bounded Ω) ∧ ∀ v : l.space.mass,
    (v : Velocity Ω) ∈ Domain.bounded Ω ∧ l.flux v ∈ Domain.bounded Ω
  /-- Simultaneous smoothing for the strong and maximum norms. -/
  derivatives : ∀ (w : MixedPath l x) (j : ℕ) (s : ℝ), 0 < s →
    let c := Flow.pointCap j L (‖x‖^2)
    s^j*‖iteratedDeriv j w.velocity s‖ ≤ c ∧
    s^j*Real.sqrt s*‖l.space.identify.symm (iteratedDeriv j w.velocity s)‖ ≤ c ∧
    s^j*s*‖stokesOperator l.space.identify (iteratedDeriv j w.velocity s)‖ ≤ c ∧
    s^j*Real.sqrt s*l.joint (iteratedDeriv j w.velocity s) ≤ L*c
  /-- The time derivative in the discrete negative norm. -/
  derivative : ∀ (w : MixedPath l x) (s : ℝ), 0 < s →
    let c := Flow.pointCap 2 L (‖x‖^2)
    negativeNorm l.space.identify (deriv w.velocity s) ≤ (c+L*c^2)/Real.sqrt s
  /-- The same interval works for the exact and mixed velocities. -/
  initial : ∀ δ, 0 < δ → 0 < b₀ δ ∧ ∀ (w : MixedPath l x) (s : ℝ), s ∈ Ioc 0 T → s ≤ b₀ δ →
    Real.sqrt s*(normAt 0 (f s)+‖grad Ω (f s)‖) ≤ δ ∧
    Real.sqrt s*l.joint (w.velocity s) ≤ δ ∧
    (∫ t in (0:ℝ)..s, ‖l.space.identify.symm (w.velocity t)‖^2) ≤ (massRadius L (‖x‖^2) δ)^2

/-- The discrete maxima of any derivative follow by applying
discrete Agmon to the scaled derivative, with no extra h factor. -/
theorem MixedPath.maximal (w : MixedPath l x) (a : ClassicalEstimates Ω κ r C)
    (b : FamilyBounds B κ β C M A) (m : l.Analysis K r) (j : ℕ) (s : ℝ) (ht : 0 < s) :
    let L := meshCost r A B.b
    s^j*Real.sqrt s*l.joint (iteratedDeriv j w.velocity s) ≤ L*Flow.pointCap j L (‖x‖^2) := by
  have sp := m.mesh.fractional (a.polygon b m.mesh.exponent l.boundedness) l.scheme m.pressure
  obtain ⟨hm,hg,hi⟩ := w.all_orders a b m j s ht
  have sc : Scaled l.space.identify s (s^j • iteratedDeriv j w.velocity s)
      (Flow.pointCap j (meshCost r A B.b) (‖x‖^2)) := by
    constructor <;> simp only [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.le j)]
    · exact hm
    · linarith only [hg]
    · linarith only [hi]
  have h := sp.toVelocityEstimates.scaled ht.le sc
  rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at h
  exact (show s^j*Real.sqrt s*l.joint (iteratedDeriv j w.velocity s)=
    Real.sqrt s*(s^j*l.joint (iteratedDeriv j w.velocity s)) by ring).le.trans h

end CNSAV.Domain
