import CNSAV.PlaneMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! Mass convergence of dominated field representatives. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {v : Mass Ω E} {w : Whole E} {r : ℝ}

omit [NormedSpace ℝ E] in
/-- A fixed L² majorant for the approximants suffices for convergence
in the mass norm. No integrability of a constant on the plane is used. -/
theorem dominated_mass {Y : ℕ → Whole E} {a : ℕ → Plane → E} {f : Plane → E}
    {b : Plane → ℝ} (ha : ∀ n, Y n =ᵐ[volume] a n) (hw : w =ᵐ[volume] f)
    (hb : MemLp b 2 volume) (h : ∀ᶠ n in atTop, ∀ t, ‖a n t‖ ≤ b t)
    (ht : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 (f t))) : Tendsto Y atTop (𝓝 w) := by
  let D (n : ℕ) (t : Plane) := ‖a n t-f t‖^2
  have he (n) : (fun t => ‖(Y n-w) t‖^2) =ᵐ[volume] D n := by
    filter_upwards [Lp.coeFn_sub (Y n) w,ha n,hw] with t h₁ h₂ h₃
    simp only [D,h₁,Pi.sub_apply,h₂,h₃]
  have hm : MemLp f 2 volume := (Lp.memLp w).ae_eq hw
  have hi : Tendsto (fun n => ∫ t, D n t) atTop (𝓝 (∫ _ : Plane, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => ‖b t+‖f t‖‖^2) ?_ ?_ (mass_integrable (hb.add hm.norm)) ?_
    · exact Eventually.of_forall fun n =>
        ((Lp.aestronglyMeasurable (Y n-w)).norm.pow 2).congr (he n)
    · filter_upwards [h] with n hn
      filter_upwards with t
      unfold D
      rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        ((add_le_add (hn t) le_rfl).trans (le_abs_self _))) 2
    · filter_upwards with t
      simpa [D] using (((ht t).sub_const (f t)).norm.pow 2)
  rw [integral_zero] at hi
  have h₂ : Tendsto (fun n => ‖Y n-w‖^2) atTop (𝓝 0) := by
    apply hi.congr
    intro n
    rw [← integral_congr_ae (he n)]
    simpa using (l2_square (Lp.memLp (Y n-w))).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def] using h₂.sqrt

/-- Positive sequence used for spatial cutoffs and mollifier radii. -/
noncomputable def radiusSeq (n : ℕ) := 1/((n:ℝ)+1)

/-- Every chosen radius is positive. -/
theorem radiusSeq_pos (n : ℕ) : 0 < radiusSeq n := by unfold radiusSeq; positivity

/-- The radii tend to zero from the right. -/
theorem radiusSeq_limit : Tendsto radiusSeq atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall radiusSeq_pos⟩

end CNSAV.Domain
