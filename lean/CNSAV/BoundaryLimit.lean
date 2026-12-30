import CNSAV.BoundarySmoothing
import CNSAV.SmoothDivergence
import CNSAV.ZoomMass

/-! From the smooth divergence formula to the continuous normal flux on the three edges. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Whole E} {p : Plane → E} {s r : ℕ → ℝ} {c x : Plane}
variable {T : Triangle} {f : Plane → Plane} {δ k : Plane → ℝ}
    {K O : Set Plane} {R a b : ℝ} {u v z : Plane} {F : Whole Plane} {D : Whole ℝ}

/-- Uniform convergence on the entire edge, including the endpoints,
implies convergence of its outward flux. -/
theorem InteriorZoom.edge_limit (hR : 0 < R) (hi : ball c (2*R) ⊆ interior T.cell)
    (hf : ContinuousOn f T.cell) (he : F =ᵐ[volume.restrict (interior T.cell)] f)
    (j : Fin 3) :
    Tendsto (fun n => edgeFlux T (smooth c R n F) j) atTop (𝓝 (edgeFlux T f j)) := by
  have ht : IntervalIntegrable (fun t => ⟪f (T.point j t),T.normal j⟫) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hf.comp (T.point_continuous j).continuousOn (fun _ => T.point_mem j)).inner
      continuousOn_const
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε/(1+‖T.normal j‖)
  have hd : 0 < d := by unfold d; positivity
  have he' : d*‖T.normal j‖ < ε := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left (lt_one_add _) hd)
    exact div_mul_cancel₀ _ (by positivity)
  filter_upwards [uniform T.convex T.compact hR hi hf he hd] with n hn
  have h : IntervalIntegrable (fun t => ⟪smooth c R n F (T.point j t),T.normal j⟫)
      volume 0 1 := (((regular c hR n F).continuous.comp (T.point_continuous j)).inner
    (continuous_const (y := T.normal j))).intervalIntegrable (μ := volume) 0 1
  rw [dist_eq_norm,edgeFlux,edgeFlux,← intervalIntegral.integral_sub h ht]
  apply lt_of_le_of_lt _ he'
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := d*‖T.normal j‖) ?_) (by simp)
  intro t hmem
  rw [uIoc_of_le zero_le_one] at hmem
  rw [← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hn _ (T.point_mem j (Ioc_subset_Icc_self hmem))) (norm_nonneg _))

/-- Pass to the limit in the oriented smooth formula. Only continuity
on the closed triangle and the weak divergence identity inside enter. -/
theorem InteriorZoom.flux (hf : ContinuousOn f T.cell)
    (he : F =ᵐ[volume.restrict (interior T.cell)] f)
    (h : DivIn (interior T.cell) F D) :
    (∫ x in interior T.cell, D x)=∑ j, edgeFlux T f j := by
  obtain ⟨c,hc⟩ := T.open_nonempty
  obtain ⟨ρ,hρ,hu⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  let R := ρ/2
  have hR : 0 < R := half_pos hρ
  have hi : ball c (2*R) ⊆ interior T.cell := by rwa [show 2*R=ρ by unfold R; ring]
  have hv := factor_limit.mul (integral_limit T c hR D)
  rw [one_mul] at hv
  apply tendsto_nhds_unique hv
  apply (tendsto_finset_sum _ (fun j _ => edge_limit hR hi hf he j)).congr'
  filter_upwards with n
  rw [← smooth_flux T (regular c hR n F),← integral_const_mul]
  exact integral_congr_ae ((ae_restrict_mem isOpen_interior.measurableSet).mono fun x hx =>
    divergence T.convex hR hi h n (interior_subset hx))

end CNSAV.Domain
