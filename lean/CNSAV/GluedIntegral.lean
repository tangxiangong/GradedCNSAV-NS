import CNSAV.GluedLipschitz
import CNSAV.PartialDerivative
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate the translation-invariant integral of a continuous piecewise smooth function. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
variable {Ω : Polygon} {n : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {x y : Plane} {a b : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {data : Plane → E}
variable {P : Plane → ℝ} {M : ℝ}
variable {D : Plane → ℝ} {v : Plane}

/-- The integral of the almost everywhere directional derivative of a
Lipschitz function supported on the closed polygon is zero. The moving
supports for small translations lie in one fixed compact ball. -/
theorem integral_glued_derivative (h₀ : ∀ z ∉ Ω.region, P z=0)
    (hm : 0 ≤ M) (hp : ∀ x y, ‖P y-P x‖ ≤ M*‖y-x‖)
    (hd : AEStronglyMeasurable D volume)
    (he : ∀ᵐ x ∂volume, HasLineDerivAt ℝ P (D x) x v) : (∫ x, D x)=0 := by
  obtain ⟨R,_,hr⟩ := Ω.bounded.subset_ball_lt 0 0
  have hc : Continuous P := (LipschitzWith.of_dist_le_mul (K := ⟨M,hm⟩)
    (f := P) (fun x y => by rw [dist_eq_norm,dist_eq_norm]; exact hp y x)).continuous
  let F (t : ℝ) (x : Plane) := P (x+t • v)
  let B := closedBall (0:Plane) (R+‖v‖)
  let K := B.indicator (fun _ => M*‖v‖)
  have hb : IsCompact B := isCompact_closedBall _ _
  have hki : Integrable K volume :=
    (integrableOn_const hb.measure_lt_top.ne).integrable_indicator hb.measurableSet
  have hz (x : Plane) (hx : x ∉ B) (t : ℝ) (ht : t ∈ ball (0:ℝ) 1) : F t x=0 := by
    apply h₀
    intro hi
    apply hx
    rw [mem_closedBall,dist_zero_right]
    have ha := hr hi
    rw [mem_ball,dist_zero_right] at ha ht
    have hv := norm_sub_le (x+t • v) (t • v)
    rw [add_sub_cancel_right,norm_smul] at hv
    exact hv.trans (add_le_add ha.le (mul_le_of_le_one_left (norm_nonneg _) ht.le))
  have hl (x : Plane) : LipschitzOnWith (Real.nnabs (K x))
      (fun t => F t x) (ball (0:ℝ) 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    by_cases hx : x ∈ B
    · rw [Real.coe_nnabs,show K x=M*‖v‖ from indicator_of_mem hx _,
        abs_of_nonneg (by positivity),dist_eq_norm,dist_eq_norm]
      refine (hp _ _).trans (le_of_eq ?_)
      rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul]
      ring
    · rw [hz x hx _ ht,hz x hx _ hs,dist_self]
      positivity
  have hi : Integrable (F 0) volume := by
    have hP : HasCompactSupport P :=
      HasCompactSupport.of_support_subset_isCompact Ω.bounded.isCompact_closure
        (fun x hx => subset_closure (by by_contra h; exact hx (h₀ x h)))
    simpa [F] using hc.integrable_of_hasCompactSupport hP
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (x₀ := 0)
    zero_lt_one (Eventually.of_forall fun t =>
      (hc.comp (continuous_id.add (continuous_const (y := t • v)))).aestronglyMeasurable)
      hi hd (Eventually.of_forall hl) hki he).2
  have hi' : (fun t => ∫ x, F t x)=(fun _ => ∫ x, P x) :=
    funext fun t => integral_add_right_eq_self P (t • v)
  rw [hi'] at h
  exact h.unique (hasDerivAt_const _ _)

end CNSAV.FEM
