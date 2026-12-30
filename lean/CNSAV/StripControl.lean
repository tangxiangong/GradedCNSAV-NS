import CNSAV.CoverIntegral
import CNSAV.StripCover

/-! Summing matching near and far majorants and controlling one side of the exterior interaction. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace BoundaryStrip
variable {B : Radii Ω} {r t d s K : ℝ} {N i j : ℕ}
    {x y z : Plane}
variable {g : Plane → ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} {R : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- One orientation of the cross-boundary interaction. -/
noncomputable def cross (Ω : Polygon) (r : ℝ) (f : Plane → E) :=
  (Ω.region ×ˢ Ω.regionᶜ).indicator (differences r f)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The cross term is dominated by a single pair of near and far
majorants. The choice of the pair may depend on both points. -/
theorem cross_point (B : Radii Ω) (hk : 1 < K) (hr : 0 < r)
    (hz : ∀ x ∉ Ω.region, f x=0) (p : Plane × Plane) :
    ∃ j : ℕ, cross Ω r f p ≤ envelope B K r (length K j) f p +
      envelope B K r (K^(j+1)) f p := by
  have hp := zero_lt_one.trans hk
  have h₀ (j) := envelope_nonneg B hp r (scale_bounds hk j).1 f p
  have h₁ (j : ℕ) := envelope_nonneg B hp r (pow_pos hp (j+1)) f p
  unfold cross
  by_cases h : p ∈ Ω.region ×ˢ Ω.regionᶜ
  · rw [indicator_of_mem h]
    have hd : 0 < dist p.1 p.2 := dist_pos.mpr (fun e => h.2 (e ▸ h.1))
    obtain ⟨j,hj|hj⟩ := cover B hk hd
    · exact ⟨j,(exterior_le hr hp (scale_bounds hk j).1 h.1 h.2 (hz _ h.2) hj).trans
        (le_add_of_nonneg_right (h₁ j))⟩
    · exact ⟨j,(exterior_le hr hp (pow_pos hp (j+1)) h.1 h.2 (hz _ h.2) hj).trans
        (le_add_of_nonneg_left (h₀ j))⟩
  · rw [indicator_of_notMem h]
    exact ⟨0,add_nonneg (h₀ _) (h₁ _)⟩

/-- The coefficient combining the two geometric sums. -/
noncomputable def bound (B : Radii Ω) (K r : ℝ) :=
  size B*factor B K r*(2*(1+cost B K r/size B)+(1-tailRatio K r)⁻¹)

/-- Nonnegativity of the cross-boundary coefficient. -/
theorem bound_nonneg (B : Radii Ω) (hk : 1 < K) (hr : 0 < r) : 0 ≤ bound B K r := by
  have ha := B.pos
  have hp := zero_lt_one.trans hk
  have hv := size_pos B
  have hd := sub_pos.mpr (tail_lt hk hr).2
  unfold bound factor cost
  positivity

/-- The original intrinsic fractional norm uniformly bounds the total
weighted sum, without assuming convergence of the exterior integral. -/
theorem Parameters.sum (a : Parameters B r K N) (hr : 0 < r) (hf : Measurable f)
    (hm : Integrable (fun x => ‖f x‖^2))
    (hi : Integrable (differences r f) ((area Ω).prod (area Ω))) (n : ℕ) :
    (∑ j ∈ Finset.range n, (size B*factor B K r*weighted B r (length K j) f +
      size B*factor B K r*weighted B r (K^(j+1)) f)) ≤
        bound B K r*(massSq f+interiorEnergy Ω r f) := by
  have ha := B.pos
  have hp := zero_lt_one.trans a.one
  have hv := size_pos B
  have hd := sub_pos.mpr (tail_lt a.one hr).2
  have he : 0 ≤ interiorEnergy Ω r f := integral_nonneg (nonneg _ _)
  have hm' := massSq_nonneg f
  have hc : 0 ≤ cost B K r/size B := by unfold cost; positivity
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← mul_add,bound,mul_assoc (size B*factor B K r)]
  refine mul_le_mul_of_nonneg_left ((add_le_add (a.hardy hr hf hm hi n)
    (far_sum B a.one hr hm n)).trans ?_) (by unfold factor; positivity)
  linarith only [he,mul_nonneg hc hm',mul_nonneg (inv_nonneg.mpr hd.le) he]

end BoundaryStrip

end CNSAV.Domain
