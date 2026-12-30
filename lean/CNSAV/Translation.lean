import CNSAV.ExpansionDerivative

/-! Translations on mass classes and a uniform bound on nearby smooth slopes. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translation by the vector t, given by evaluation at x+t. -/
noncomputable def shift (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : Plane) :
    Whole E →ₗᵢ[ℝ] Whole E :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x+t) (measurePreserving_add_right volume t)

/-- Translation of an L² representative. -/
theorem shift_ae (t : Plane) (x : Whole E) :
    shift E t x =ᵐ[volume] (fun z => x (z+t)) :=
  Lp.coeFn_compMeasurePreserving x (measurePreserving_add_right volume t)

/-- Shift of an arbitrary representative of the same mass field. -/
theorem shift_rep {x : Whole E} {f : Plane → E} (t : Plane) (he : x =ᵐ[volume] f) :
    shift E t x =ᵐ[volume] (fun z => f (z+t)) :=
  (shift_ae t x).trans ((measurePreserving_add_right volume t).quasiMeasurePreserving.ae_eq he)

/-- Shift by zero is the identity. -/
theorem shift_zero (x : Whole E) : shift E 0 x=x :=
  Lp.ext ((shift_ae 0 x).trans (Eventually.of_forall (fun _ => by simp)))

/-- Uniform support of the slopes for a smooth compact function at
nearby parameters, expressed as an integrable square majorant. -/
theorem shift_majorant (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (t : Plane) (s : ℝ) :
    ∃ b : Plane → ℝ, Integrable (fun z => (b z)^2) ∧
    ∀ᶠ d in 𝓝[≠] s, ∀ᵐ z ∂volume,
      ‖slope (fun r : ℝ => f (z+r • t)) s d-fderiv ℝ f (z+s • t) t‖ ≤ b z := by
  classical
  obtain ⟨M,_,hb⟩ := smooth_derivative_bound hf hc
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport f) from hc).isBounded.subset_closedBall 0
  let K := Metric.closedBall (0 : Plane) (R+(|s|+1)*‖t‖)
  refine ⟨K.indicator (fun _ => 2*M*‖t‖),?_,?_⟩
  · have hi : MemLp (K.indicator (fun _ => 2*M*‖t‖)) 2 volume :=
      (memLp_indicator_iff_restrict Metric.isClosed_closedBall.measurableSet).mpr (by
        haveI : IsFiniteMeasure (volume.restrict K) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
        exact memLp_const _)
    simpa only [Real.norm_eq_abs,sq_abs] using mass_integrable hi
  · have hlt : ∀ᶠ d in 𝓝 s, |d| < |s|+1 :=
      continuous_abs.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin,hlt.filter_mono nhdsWithin_le_nhds] with d hd hd'
    filter_upwards with z
    by_cases hz : z ∈ K
    · rw [indicator_of_mem hz]
      exact line_slope hf hb z t hd
    have ha (a : ℝ) (h : |a| ≤ |s|+1) : z+a • t ∉ tsupport f := by
      intro hm
      have hr := hR hm
      rw [Metric.mem_closedBall,dist_zero_right] at hr
      apply hz
      rw [Metric.mem_closedBall,dist_zero_right]
      have he := norm_sub_le (z+a • t) (a • t)
      rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at he
      exact he.trans (add_le_add hr (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
    have h₁ := ha s (by linarith)
    have h₂ := ha d hd'.le
    have h₃ : fderiv ℝ f (z+s • t)=0 := by
      by_contra hn
      exact h₁ (support_fderiv_subset ℝ hn)
    rw [indicator_of_notMem hz,slope_def_module,image_eq_zero_of_notMem_tsupport h₁,
      image_eq_zero_of_notMem_tsupport h₂,h₃]
    simp

end CNSAV.Domain
