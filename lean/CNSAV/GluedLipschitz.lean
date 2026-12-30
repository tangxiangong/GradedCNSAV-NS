import CNSAV.CellMeasure
import Mathlib.Analysis.Calculus.MeanValue

/-! A compactly supported function smooth on each closed triangle is Lipschitz when its traces match. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
variable {Ω : Polygon} {n : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {x y : Plane} {a b : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {data : Plane → E}
variable {P : Plane → ℝ} {M : ℝ}

/-- A common bound for the local increments based at every point
also bounds the full segment. Only the increment radius may depend on the point. -/
theorem lip_of_increments (h : ∀ z, ∀ᶠ w in 𝓝 z, ‖P w-P z‖ ≤ M*‖w-z‖) (x y : Plane) :
    ‖P y-P x‖ ≤ M*‖y-x‖ := by
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun z => by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_eq_norm]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (h z)
      (by simpa using ((continuous_const.mul (continuous_id.sub
        (continuous_const (y := z))).norm).tendsto z :
          Tendsto (fun w => M*‖w-z‖) _ _))
  let p (t : ℝ) := x+t • (y-x)
  have hp : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  let S := {t : ℝ | ‖P (p t)-P x‖ ≤ M*t*‖y-x‖}
  have hs : IsClosed (S ∩ Icc 0 1) := (isClosed_le ((hc.comp hp).sub continuous_const).norm
    ((continuous_const.mul continuous_id).mul continuous_const)).inter isClosed_Icc
  have hn : (0:ℝ) ∈ S := by simp [S,p]
  have he : Icc (0:ℝ) 1 ⊆ S := hs.Icc_subset_of_forall_mem_nhdsWithin hn (by
    rintro t ⟨ht,_⟩
    have hz := ((hp.tendsto t).eventually (h (p t))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi t))
    filter_upwards [hz,self_mem_nhdsWithin] with w hw hw'
    have eq : p w-p t=(w-t) • (y-x) := by unfold p; module
    rw [eq,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (le_of_lt hw'))] at hw
    change ‖P (p t)-P x‖ ≤ M*t*‖y-x‖ at ht
    exact (norm_sub_le_norm_sub_add_norm_sub _ (P (p t)) _).trans
      ((add_le_add hw ht).trans (le_of_eq (by ring))))
  simpa [S,p] using he (right_mem_Icc.mpr zero_le_one)

/-- Closed cells give a common local increment estimate for a single-valued
function smooth on each triangle and zero on the closed exterior.
The constant is used only for distributional integration by parts. -/
theorem glued_lip (mesh : Triangulation Ω n h A)
    (h₀ : ∀ z ∉ Ω.region, P z=0)
    (hp : ∀ i, ∃ p, ContDiff ℝ ∞ p ∧ EqOn P p (mesh.elem i).cell) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖P y-P x‖ ≤ M*‖y-x‖ := by
  choose p hs he using hp
  choose C hc using fun i => (mesh.elem i).compact.exists_bound_of_continuousOn
    ((hs i).continuous_fderiv (by simp)).continuousOn
  obtain ⟨M,hm,hc'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => eventually_ge_atTop (C i))).exists
  refine ⟨M,hm,lip_of_increments ?_⟩
  intro z
  have h₁ : ∀ᶠ w in 𝓝 z, ∀ i, w ∈ (mesh.elem i).cell → z ∈ (mesh.elem i).cell := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : z ∈ (mesh.elem i).cell
    · exact Eventually.of_forall fun _ _ => hi
    · filter_upwards [(mesh.elem i).compact.isClosed.isOpen_compl.mem_nhds hi]
        with w hw hw' using (hw hw').elim
  have h₂ : ∀ᶠ w in 𝓝 z, w ∉ Ω.region → z ∉ Ω.region := by
    by_cases hi : z ∈ Ω.region
    · filter_upwards [Ω.isOpen.mem_nhds hi] with w hw hw' using (hw' hw).elim
    · exact Eventually.of_forall fun _ _ => hi
  filter_upwards [h₁,h₂] with w hw hw'
  by_cases hi : w ∈ Ω.region
  · have hu := subset_closure hi
    rw [← mesh.cover] at hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    rw [he i hi,he i (hw i hi)]
    exact (mesh.elem i).convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hs i).differentiable (by simp) x)
      (fun x hx => (hc i x hx).trans (hc' i)) (hw i hi) hi
  · rw [h₀ _ hi,h₀ _ (hw' hi),sub_zero,norm_zero]
    positivity

end CNSAV.FEM
