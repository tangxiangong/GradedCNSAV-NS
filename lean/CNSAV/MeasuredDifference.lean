import CNSAV.PhysicalGradients
import CNSAV.OverlapError

/-! Conversion of shared midpoint consistency to actual gradient differences in the overlap norm. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {c : TimeChoice} {D : ℝ}
    {i m : ℕ}
variable {a H : ℝ} {L : ℕ}

/-- Integrated discrepancy in the gradient norm, on exactly the
overlap of the original increments with the observation interval. -/
noncomputable def Level.measured (l : Level Ω A e) (g : Schedule T α G) (a : ℝ)
    (u v : ℕ → l.space.mass) :=
  g.observed a fun i => ‖grad Ω (↑(u i)-↑(v i))‖

/-- Two computed arrays compared against a common velocity at
each true midpoint give an estimate in the exact measurement norm. -/
theorem Level.difference (l : Level Ω A e) (g : Schedule T α G) (ha : 0 < a) (ha' : a ≤ T)
    (u v w : ℕ → l.space.mass) {B₁ B₂ : ℝ} (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂)
    (hu : ∀ i, 1 ≤ i → i ≤ g.N+2 → a ≤ g.t i →
      ‖l.space.identify.symm (u i-w i)‖ ≤ B₁*g.size^2)
    (hv : ∀ i, 1 ≤ i → i ≤ g.N+2 → a ≤ g.t i →
      ‖l.space.identify.symm (v i-w i)‖ ≤ B₂*g.size^2) :
    l.measured g a u v ≤ Real.sqrt (T-a)*(B₁+B₂)*g.size^2 := by
  apply g.observed_bound ha ha' _ (add_nonneg h₁ h₂)
  intro i lo hi ht
  refine ⟨norm_nonneg _,?_⟩
  change ‖grad Ω ((u i-v i : l.space.mass) : Velocity Ω)‖ ≤ _
  rw [l.gradient,← sub_sub_sub_cancel_right (u i) (v i) (w i),map_sub,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hu i lo hi ht) (hv i lo hi ht))

end CNSAV.Domain
