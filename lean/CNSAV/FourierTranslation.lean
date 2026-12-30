import CNSAV.SchwartzPairing
import CNSAV.PhaseKernel

/-! Plancherel identity for a finite difference of an inverse Schwartz transform. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}
variable {F H : Plane → ℂ}

/-- Multiplication by the phase defect corresponds to a spatial difference. -/
theorem inverse_defect (hF : Integrable F) (p z : Plane) :
    𝓕⁻ (fun ξ => defect p ξ*F ξ) z=𝓕⁻ F z-𝓕⁻ F (z-p) := by
  have h (w : Plane) := oscillatory hF (b := fun ξ => ⟪w,ξ⟫) (by fun_prop)
  rw [inverse_eq,inverse_eq,inverse_eq,← integral_sub (h z) (h (z-p))]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [defect,inner_sub_left,sub_eq_add_neg ⟪z,ξ⟫,wave_add]
  ring

set_option maxHeartbeats 1200000 in
/-- The reciprocal identity follows by translating the input of the forward transform. -/
theorem forward_difference (hH : Integrable H) (p ξ : Plane) :
    𝓕 (fun z => H z-H (z-p)) ξ = defect p ξ*𝓕 H ξ := by
  have hb : Continuous (fun z : Plane => -⟪z,ξ⟫) := by fun_prop
  have h (w : Plane → ℂ) (hw : Integrable w) := oscillatory hw hb
  have hs : Integrable (fun z => H (z-p)) :=
    (measurePreserving_sub_right volume p).integrable_comp_of_integrable hH
  have ht : (∫ z, wave (-⟪z,ξ⟫)*H (z-p))=wave (-⟪p,ξ⟫)*𝓕 H ξ := by
    rw [← integral_add_right_eq_self (fun z => wave (-⟪z,ξ⟫)*H (z-p)) p,
      forward_eq,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    simp only [add_sub_cancel_right,inner_add_left,neg_add,wave_add]
    ring
  rw [forward_eq]
  simp_rw [mul_sub]
  rw [integral_sub (h _ hH) (h _ hs),ht,← forward_eq,defect]
  ring

/-- The L² mass of the shift is given by the squared mode difference.
This avoids any formal exchange of singular double integrals. -/
theorem difference_square (f : SchwartzMap Plane ℂ) (p : Plane) :
    (∫ z, ‖back f z-back f (z-p)‖^2)=∫ ξ, ‖defect p ξ‖^2*‖f ξ‖^2 := by
  let H := fun z => back f z-back f (z-p)
  let F := fun ξ => defect p ξ*f ξ
  have hi : Integrable H :=
    (back f).integrable.sub ((measurePreserving_sub_right volume p).integrable_comp_of_integrable
      (back f).integrable)
  have hj : Integrable F := by
    have hf : Integrable (⇑f) := f.integrable
    have hu := oscillatory hf (b := fun ξ => -⟪p,ξ⟫) (by fun_prop)
    simpa only [F,defect,sub_mul,one_mul,Pi.sub_def] using hf.sub hu
  have he : 𝓕 H=F := by
    ext ξ
    rw [show 𝓕 H ξ=_ from forward_difference (back f).integrable p ξ,forward_back]
  have hg : 𝓕⁻ F=H := by
    ext z
    rw [show 𝓕⁻ F z=_ from inverse_defect f.integrable p z,← back_eq]
  have hm := plancherel hj hi he hg
  simpa only [F,H,norm_mul,mul_pow] using hm

end Potential

end CNSAV.Domain
