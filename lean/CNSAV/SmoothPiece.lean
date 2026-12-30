import CNSAV.CellPullback
import CNSAV.PartialDerivative

/-! Smooth polynomial pieces and their zero-extended derivatives. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {Ω : Polygon} {n k : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E} {φ : Plane → ℝ}

/-- Classical derivatives are weak derivatives in every open cell.
The compact test and its derivative both vanish outside the cell. -/
theorem smooth_weak {O : Set Plane} (hf : ContDiff ℝ ∞ f) :
    WeakDerivative O f (fderiv ℝ f) := by
  rintro φ ⟨hp,hc,hs⟩ v
  have h₁ := (hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have h₂ := (hp.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have he : ∀ x ∉ O, φ x=0 := fun _ hx => Classical.byContradiction
    (fun hn => hx (hs (subset_closure hn)))
  have hd : ∀ x ∉ O, fderiv ℝ φ x=0 := fun _ hx => Classical.byContradiction
    (fun hn => hx (hs (support_fderiv_subset ℝ hn)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [he x hx,zero_smul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [hd x hx,ContinuousLinearMap.zero_apply,zero_smul])]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    ((h₂.smul hf.continuous).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).smul_right))
    ((hp.continuous.smul h₁).integrable_of_hasCompactSupport hc.smul_right)
    ((hp.continuous.smul hf.continuous).integrable_of_hasCompactSupport hc.smul_right)
    (hp.differentiable (by simp)) (hf.differentiable (by simp))

/-- A smooth function on a physical element supplies the exact
local pair of zero extensions for the difference argument. -/
theorem smooth_piece [MeasurableSpace E] [BorelSpace E] (T : Triangle)
    (hf : ContDiff ℝ ∞ f) : Piece T ((interior T.cell).indicator f)
      ((interior T.cell).indicator (fderiv ℝ f)) := by
  have h := hf.continuous_fderiv (by simp)
  exact cut_piece hf.continuous.measurable h.stronglyMeasurable
    (mass_integrable (compact_mass T.compact hf.continuous))
    (mass_integrable (compact_mass T.compact h)) (smooth_weak hf)

end CNSAV.FEM
