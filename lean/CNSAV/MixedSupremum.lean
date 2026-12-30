import CNSAV.MixedLow
import CNSAV.MixedHigh

/-! Uniform transfer of the continuous divergence test to Taylor–Hood and MINI on a family with fixed geometric constant. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed

/-- A single strictly positive lower bound for the divergence quotients,
chosen before the number, size, connectivity and element choice of the mesh. -/
theorem discrete (ht : ContinuousTest Ω C) (hc : 0 < C) (ha : 1 ≤ A) :
    ∃ β : ℝ, 0 < β ∧ ∀ (e : Element) (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h A),
      InteriorRows mesh e → InfSup mesh e β := by
  obtain ⟨P,ref⟩ := polynomial_constant
  have hp := zero_lt_one.trans_le ref.vector.one
  have hb := meanBubble_pos
  have hk : 0 < highCost A P C := by unfold highCost; positivity
  refine ⟨min (1/(96*A*C)) (1/highCost A P C),by positivity,?_⟩
  intro e n h mesh hr q hq hm hn
  rcases le_total (12*C*(h*‖gradQ Ω q‖)) ‖q‖ with hl|hl
  · exact (min_le_left _ _).trans (small ht hc hq hm hn e hl)
  · exact (min_le_right _ _).trans (large hc ref hq hn hr hl)

end Mixed

end CNSAV.Domain
