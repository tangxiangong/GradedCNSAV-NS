import CNSAV.MeanConsistency
import CNSAV.Reference

/-! Consistency of the two-step extrapolation, the weighted endpoint
value and the midpoint sample for Banach-valued curves. The preceding
step may be longer than the current step. -/

namespace CNSAV.Paper
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lipschitz_interval {v v' : ℝ → E} {a b x y C : ℝ}
    (der : ∀ s ∈ Icc a b, HasDerivAt v (v' s) s)
    (bound : ∀ s ∈ Icc a b, ‖v' s‖ ≤ C)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : ‖v y-v x‖ ≤ C*|y-x| := by
  rw [← Real.norm_eq_abs]
  exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (der s hs).hasDerivWithinAt) bound hx hy

/-- First-order Taylor remainder for two points in either order on a
closed interval. The segment used in the estimate has length |y-x|. -/
theorem taylor_difference {v v' v'' : ℝ → E} {a b x y C : ℝ}
    (der : ∀ s ∈ Icc a b, HasDerivAt v (v' s) s)
    (der' : ∀ s ∈ Icc a b, HasDerivAt v' (v'' s) s)
    (bound : ∀ s ∈ Icc a b, ‖v'' s‖ ≤ C)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖v y-v x-(y-x) • v' x‖ ≤ C*(y-x)^2 := by
  let w z := v z-z • v' x
  have hc := (norm_nonneg _).trans (bound x hx)
  have sub : Icc (min x y) (max x y) ⊆ Icc a b :=
    Icc_subset_Icc (le_min hx.1 hy.1) (max_le hx.2 hy.2)
  have dw (z) (hz : z ∈ Icc (min x y) (max x y)) :
      HasDerivAt w (v' z-v' x) z := by
    simpa only [w,Pi.sub_def,one_smul] using
      (der z (sub hz)).sub ((hasDerivAt_id' z).smul_const (v' x))
  have small (z) (hz : z ∈ Icc (min x y) (max x y)) : ‖v' z-v' x‖ ≤ C*|y-x| := by
    apply (lipschitz_interval der' bound hx (sub hz)).trans
    apply mul_le_mul_of_nonneg_left _ hc
    rcases le_total x y with h|h
    · rw [min_eq_left h,max_eq_right h] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr h)]
      exact sub_le_sub_right hz.2 x
    · rw [min_eq_right h,max_eq_left h] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [hz.1]
  have h := lipschitz_interval dw small (left_mem_uIcc (a := x) (b := y))
    (right_mem_uIcc (a := x) (b := y))
  rw [mul_assoc,← sq,sq_abs] at h
  rwa [show v y-v x-(y-x) • v' x=w y-w x by unfold w; module]

variable [CompleteSpace E]

/-- Uniform Taylor data over the two steps ending at b. All three spatial
norms use this same statement after a fixed linear change of variable. -/
structure TaylorData (v v' v'' : ℝ → E) (c b C : ℝ) : Prop where
  /-- Uniform amplitude. -/
  size : ∀ x ∈ Icc c b, ‖v x‖ ≤ C
  /-- First derivative. -/
  first : ∀ x ∈ Icc c b, HasDerivAt v (v' x) x ∧ ‖v' x‖ ≤ C/b
  /-- Second derivative. -/
  second : ∀ x ∈ Icc c b, HasDerivAt v' (v'' x) x ∧ ‖v'' x‖ ≤ C/b^2

namespace TaylorData
variable {v v' v'' : ℝ → E} {a b c C θ R : ℝ} {M : E} (d : TaylorData v v' v'' c b C)
include d

/-- A fluctuation about the actual integral mean is first-order in the local ratio. -/
theorem fluctuation (ha : c ≤ a) (hb : a < b) (hp : 0 < b)
    (mean : (∫ x in a..b, v x) = (b-a) • M) {x : ℝ} (hx : x ∈ Icc a b) :
    ‖v x-M‖ ≤ C*((b-a)/b) := by
  have sub : Icc a b ⊆ Icc c b := Icc_subset_Icc ha le_rfl
  have hc := (norm_nonneg _).trans (d.size x (sub hx))
  have hk := sub_pos.mpr hb
  have hv : IntervalIntegrable v volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb.le]
    exact fun s hs => (d.first s (sub hs)).1.continuousAt.continuousWithinAt
  have h : ‖∫ y in a..b, v x-v y‖ ≤ C*((b-a)/b)*|b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hb.le] at hy
    have h := lipschitz_interval (fun s hs => (d.first s hs).1)
      (fun s hs => (d.first s hs).2) (sub (Ioc_subset_Icc_self hy)) (sub hx)
    apply h.trans
    rw [show C*((b-a)/b)=(C/b)*(b-a) by ring]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])) (by positivity)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hv,mean,
    intervalIntegral.integral_const,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos hk,mul_comm (C*_)] at h
  exact le_of_mul_le_mul_left h hk

/-- Common second-order Taylor bounds. The lines bound the weighted
stage against its mean and midpoint, and the two-step extrapolation
against the mean, respectively. -/
theorem affine (ha : c < a) (hb : a < b) (hp : 0 < b)
    (ratio : a-c ≤ R*(b-a)) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (offset : |θ-1/2| ≤ (b-a)/(2*b))
    (mean : (∫ x in a..b, v x) = (b-a) • M) :
    let r := (b-a)/(a-c)
    let l := ((b-a)/b)^2
    let Z := θ • v b+(1-θ) • v a
    ‖Z-M‖ ≤ 3*C*l ∧ ‖Z-v ((a+b)/2)‖ ≤ 3*C*l ∧
      ‖(1+r/2) • v a-(r/2) • v c-M‖ ≤ (4+R)*C*l := by
  intro r l Z
  have hk := sub_pos.mpr hb
  have hk' := sub_pos.mpr ha
  have sub : Icc a b ⊆ Icc c b := Icc_subset_Icc ha.le le_rfl
  have ia : a ∈ Icc c b := ⟨ha.le,hb.le⟩
  have hc := (norm_nonneg _).trans (d.size a ia)
  have first := (d.first a ia).2
  have w := weighted_mean_error v v' v'' M hb hθ hθ' (div_nonneg hc (by positivity))
    (fun x hx => (d.first x (sub hx)).1) (fun x hx => (d.second x (sub hx)).1)
    first (fun x hx => (d.second x (sub hx)).2) mean
  let P := v a+((b-a)/2) • v' a
  let D x := v x-v a-(x-a) • v' a
  have rem (x : ℝ) (hx : x ∈ Icc c b) : ‖D x‖ ≤ C/b^2*(x-a)^2 :=
    taylor_difference (fun s hs => (d.first s hs).1)
      (fun s hs => (d.second s hs).1) (fun s hs => (d.second s hs).2) ia hx
  have sq : C/b^2*(b-a)^2 = C*l := by unfold l; ring
  have off : |θ-1/2| *(b-a)*(C/b) ≤ C*l/2 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right offset hk.le)
      (by positivity : 0 ≤ C/b)).trans_eq
    unfold l
    ring
  have pos : 0 ≤ C*l := by unfold l; positivity
  have eZ : ‖Z-P‖ ≤ C*l+C*l/2 := by
    rw [show Z-P=θ • D b+((θ-1/2)*(b-a)) • v' a by unfold Z P D; module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hθ,abs_mul,abs_of_pos hk]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hθ').trans
      ((rem b (right_mem_Icc.mpr (ha.le.trans hb.le))).trans_eq sq))
      ((mul_le_mul_of_nonneg_left first (by positivity)).trans off)
  have eM : ‖P-M‖ ≤ 3*C*l := by
    have w' := weighted_mean_error v v' v'' M (θ := 1/2) hb (by norm_num) (by norm_num)
      (div_nonneg hc (by positivity)) (fun x hx => (d.first x (sub hx)).1)
      (fun x hx => (d.second x (sub hx)).1) first (fun x hx => (d.second x (sub hx)).2) mean
    have dv := rem b (right_mem_Icc.mpr (ha.le.trans hb.le))
    rw [show P-M=((1/2:ℝ) • v b+(1-1/2:ℝ) • v a-M)-(1/2:ℝ) • D b by unfold P D; module]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    rw [sub_self,abs_zero,zero_mul,zero_mul] at w'
    linarith only [w',sq,dv,pos]
  refine ⟨by unfold Z; linarith only [w,sq,off,pos],?_,?_⟩
  · have hm := rem ((a+b)/2) (by constructor <;> linarith)
    rw [show Z-v ((a+b)/2)=Z-P-D ((a+b)/2) by unfold P D; module]
    apply (norm_sub_le _ _).trans
    rw [show (a+b)/2-a=(b-a)/2 by ring] at hm
    linarith only [hm,sq,eZ,pos]
  · have hr : 0 ≤ r := div_nonneg hk.le hk'.le
    have hid : r*(a-c)=b-a := div_mul_cancel₀ _ hk'.ne'
    rw [show (1+r/2) • v a-(r/2) • v c-M=P-M-(r/2) • D c by
      unfold P D; match_scalars <;> linarith only [hid]]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ r/2)]
    have h₁ := mul_le_mul_of_nonneg_left (rem c (left_mem_Icc.mpr (ha.le.trans hb.le)))
      (show 0 ≤ r/2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left ratio (show 0 ≤ C/b^2*(b-a) by positivity)
    have h₃ := congrArg (fun x => C/b^2*x*(a-c)) hid
    dsimp only at h₃
    rw [← sq] at pos
    have sqR : R*(C/b^2*(b-a)^2) = R*(C*l) := by rw [sq]
    linarith only [h₁,h₂,h₃,pos,eM,sq,sqR,mul_nonneg (show 0 ≤ R by
      exact nonneg_of_mul_nonneg_left (hk'.le.trans ratio) hk) pos]

end TaylorData
end CNSAV.Paper
