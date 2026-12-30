import CNSAV.RTAffineData
import CNSAV.BoundarySmoothing
import CNSAV.ReferenceExtension

/-! Convergence of a fitted trace at both endpoints under inward regularization on the simplex. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e : Fin 3 → ℝ × ℝ} {L : Plane →L[ℝ] Plane}
variable {F : Whole Plane} {G : Whole (Plane →L[ℝ] Plane)} {B : Radii simplex}
    {P Q : Plane → Plane →L[ℝ] Plane}

/-- Each edge coefficient is Lipschitz in the uniform norm on the closed
reference cell. The constant is independent of the two fields. -/
theorem fit_lipschitz (j : Fin 3) (s : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ f g : Plane → Plane, Continuous f → Continuous g → ∀ a : ℝ, 0 ≤ a →
      (∀ x ∈ reference, ‖f x-g x‖ ≤ a) →
      ‖fit (trace f j) s-fit (trace g j) s‖ ≤ a*M := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) (kernel_continuous s).continuousOn
  refine ⟨|D| * ‖direction j‖,by positivity,?_⟩
  intro f g hf hg a ha h
  rw [← fit_sub (trace_continuous hf _) (trace_continuous hg _),fit]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := a*(|D| * ‖direction j‖)) ?_) (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have hm : refSide j t ∈ reference := by
    refine (reference_iff _).mpr ?_
    obtain ⟨h₀,h₁,h₂⟩ := refSide_eq t
    fin_cases j <;> simp [h₀,h₁,h₂] <;> constructor <;> linarith only [ht.1,ht.2]
  simp only [trace,← direction_apply,← map_sub,norm_mul]
  have he := ((direction j).le_opNorm (f (refSide j t)-g (refSide j t))).trans
    (mul_le_mul_of_nonneg_left (h _ hm) (norm_nonneg _))
  exact (mul_le_mul ((hD _ (Ioc_subset_Icc_self ht)).trans (le_abs_self _))
    he (norm_nonneg _) (abs_nonneg _)).trans_eq (by ring)

/-- The projected endpoint observation converges for a continuous representative.
No value of the whole-space mass outside the triangle enters the trace. -/
theorem observation_limit (B : Radii simplex) (hf : Continuous f)
    (he : F =ᵐ[area simplex] f) (j : Fin 3) (s : ℝ) :
    Tendsto (fun n => fit (trace (InteriorZoom.smooth B.center B.a n F) j) s)
      atTop (𝓝 (fit (trace f j) s)) := by
  obtain ⟨C,hC,h⟩ := fit_lipschitz j s
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε/(1+C)
  have hd : 0 < d := by unfold d; positivity
  have hl : d*C < ε :=
    (mul_lt_mul_of_pos_left (lt_one_add _) hd).trans_eq (div_mul_cancel₀ _ (by positivity))
  have hc : Convex ℝ reference := convex_convexHull _ _
  filter_upwards [InteriorZoom.uniform hc compact_reference B.pos B.inside
    hf.continuousOn he hd] with n hn
  rw [dist_eq_norm]
  exact (h _ f (InteriorZoom.regular _ B.pos _ _).continuous hf d hd.le hn).trans_lt hl

end Raviart

end CNSAV.Domain
