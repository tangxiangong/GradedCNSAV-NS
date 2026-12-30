import CNSAV.ModulusDerivatives
import CNSAV.OrdinaryPlane

/-! Convolution as an explicit trial for unrestricted full-plane interpolation. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
open Scale

/-- Bound the squared sum norm by the mass and the two squared columns. -/
theorem squares {a b c m g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g)
    (h : a ≤ m) (he : g ≤ b+c) :
    (a+g)^2 ≤ 2*m^2+4*(b^2+c^2) := by
  have hm := pow_le_pow_left₀ ha h 2
  have hf := pow_le_pow_left₀ hg he 2
  nlinarith [sq_nonneg (a-g),sq_nonneg (b-c)]

/-- A single constant serves all mass fields and all radii. -/
theorem smoothed_trial : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Whole Plane, ∀ d : ℝ, 0 < d →
    wholeCouple.key x d ≤ 2*d^2*‖x‖^2+C*(d⁻¹^2*disk x d) := by
  obtain ⟨A,ha,hm⟩ := mass_bound
  obtain ⟨B,hb,hu⟩ := directional_bound (axis 0)
  obtain ⟨D,hd,hv⟩ := directional_bound (axis 1)
  refine ⟨A+4*(B+D),by positivity,?_⟩
  intro x d hp
  have a := scaled_density hp
  have he := a.gradient_columns x
  apply (wholeCouple.trial_le x he.1 d).trans
  change ‖x-a.mass x‖^2+d^2*(‖a.mass x‖+‖wholeGradient (a.mass x)‖)^2 ≤ _
  have hf := squares (norm_nonneg _) (norm_nonneg _) (a.contraction x) he.2
  have hg := mul_le_mul_of_nonneg_left hf (sq_nonneg d)
  linarith only [hm d hp x,hg,hu d hp x,hv d hp x]

/-- Combining the zero trial and the disk trial gives an integrable
mass term, plus the disk average with its precise power of the scale. -/
theorem weighted_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Couple V} {v : V} {m D A : ℝ} (hd : 0 < d) (hc : 0 ≤ C) (hD : 0 ≤ D)
    (h₀ : L.key v d ≤ m^2)
    (h : L.key v d ≤ A*d^2*m^2+C*(d⁻¹^2*D)) (r : ℝ) :
    L.integrand v r d ≤ (A+1)*m^2*(Scale.weight r d*(d^2*1/(1+d^2*1)))+
      C*(d^(-2*r-3)*D) := by
  have ha : 0 ≤ C*(d⁻¹^2*D) := by positivity
  have ht : L.key v d ≤ (A+1)*m^2*(d^2*1/(1+d^2*1))+C*(d⁻¹^2*D) := by
    rw [← sub_le_iff_le_add,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [h,mul_le_mul_of_nonneg_left h₀ (sq_nonneg d),
      mul_nonneg (sq_nonneg d) ha]
  have he : Scale.weight r d*d⁻¹^2=d^(-2*r-3) := by
    rw [Scale.weight,inv_pow,← Real.rpow_two,← Real.rpow_neg hd.le,
      ← Real.rpow_add hd]
    congr 1
    ring
  unfold Couple.integrand
  apply (mul_le_mul_of_nonneg_left ht (weight_nonneg r hd)).trans_eq
  rw [← he]
  ring

/-- Full-plane comparison at arbitrary scale and order. -/
theorem majorant : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, ∀ x : Whole Plane, ∀ d ∈ Ioi (0:ℝ),
    wholeCouple.integrand x r d ≤ 3*‖x‖^2*(Scale.weight r d*(d^2*1/(1+d^2*1)))+
      C*(d^(-2*r-3)*disk x d) := by
  obtain ⟨C,hc,h⟩ := smoothed_trial
  refine ⟨C,hc,?_⟩
  intro r x d hd
  have hz := wholeCouple.trial_le x (wholeCouple.high.zero_mem) d
  have h₀ : wholeCouple.key x d ≤ ‖x‖^2 := by
    simpa [Couple.cost,wholeCouple,wholeFirst] using hz
  simpa only [show (2:ℝ)+1=3 by norm_num] using
    weighted_bound hd hc (disk_nonneg _ _) h₀ (h x d hd) r

end Upper

end CNSAV.Domain
