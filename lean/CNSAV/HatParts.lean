import CNSAV.LinearHat
import CNSAV.IntegerBeta

/-! One-dimensional integration by parts for the two branches of a linear hat. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {d : ℝ} {p q : ℝ → ℝ}

namespace Hat
variable (h : Hat)

private theorem split_branches {f g : ℝ → ℝ}
    (hp : Continuous p) (hf : Continuous f) (hg : Continuous g) :
    (∫ t in Ioo (0:ℝ) 1, p t*((Ioc h.a h.b).indicator f t+(Ioc h.b h.c).indicator g t))=
      (∫ t in h.a..h.b, p t*f t)+(∫ t in h.b..h.c, p t*g t) := by
  have h₀ : Ioc h.a h.b ⊆ Ioo (0:ℝ) 1 :=
    fun _ ht => ⟨h.left.trans ht.1,ht.2.trans_lt (h.down.trans h.right)⟩
  have h₁ : Ioc h.b h.c ⊆ Ioo (0:ℝ) 1 :=
    fun _ ht => ⟨(h.left.trans h.up).trans ht.1,ht.2.trans_lt h.right⟩
  have hi {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
      IntegrableOn ((Ioc a b).indicator (fun t => p t*f t)) (Ioo (0:ℝ) 1) :=
    ((integrable_indicator_iff measurableSet_Ioc).mpr
      (hp.mul hf).integrableOn_Ioc).integrableOn
  simp_rw [mul_add,← indicator_mul_right _ p]
  rw [integral_add (hi hf) (hi hg),setIntegral_indicator measurableSet_Ioc,
    setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right h₀,
    inter_eq_self_of_subset_right h₁,intervalIntegral.integral_of_le h.up.le,
    intervalIntegral.integral_of_le h.down.le]

/-- The peak terms from the two intervals cancel, so the weak
derivative is the displayed slope and has no point mass. -/
theorem parts (hq : Continuous q) (hd : ∀ t, HasDerivAt p (q t) t) :
    (∫ t in Ioo (0:ℝ) 1, p t*h.slope t)= -(∫ t in Ioo (0:ℝ) 1, q t*h.value t) := by
  have hp := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  let f (t : ℝ) := (t-h.a)/(h.b-h.a)
  let g (t : ℝ) := (h.c-t)/(h.c-h.b)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hf' (t) : HasDerivAt f (h.b-h.a)⁻¹ t := by
    simpa [f,one_div] using ((hasDerivAt_id' t).sub_const h.a).div_const (h.b-h.a)
  have hg' (t) : HasDerivAt g (-(h.c-h.b)⁻¹) t := by
    simpa [g,neg_div,one_div] using ((hasDerivAt_id' t).const_sub h.c).div_const (h.c-h.b)
  have e {a b : ℝ} {v : ℝ → ℝ} {d : ℝ} (hv : Continuous v)
      (hdv : ∀ t, HasDerivAt v d t) :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := a) (b := b) (v' := fun _ => d) hp.continuousOn hv.continuousOn
      (fun x _ => hd x) (fun x _ => hdv x)
      (hq.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
  unfold slope value
  rw [h.split_branches hp continuous_const continuous_const,h.split_branches hq hf hg,
    e hf hf',e hg hg']
  simp [f,g,div_self (sub_pos.mpr h.up).ne',div_self (sub_pos.mpr h.down).ne']
  ring

end Hat

end CNSAV.Experiment
