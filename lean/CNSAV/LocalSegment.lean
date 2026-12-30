import CNSAV.SegmentCost

/-! A squared-increment estimate along the entire unit segment for smooth vector and matrix fields. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}

/-- On the unit interval the square of an integral is bounded by the
integral of the square, by completing the square about the mean. -/
theorem unit_square {q : ℝ → ℝ} (hq : Continuous q) :
    (∫ t in Ioc (0:ℝ) 1, q t)^2 ≤ ∫ t in Ioc (0:ℝ) 1, q t^2 := by
  let m := ∫ t in Ioc (0:ℝ) 1, q t
  have hi : IntegrableOn q (Ioc 0 1) := (hq.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun t => q t^2) (Ioc 0 1) :=
    ((hq.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hc : IntegrableOn (fun _ => m^2) (Ioc (0:ℝ) 1) := integrableOn_const
    (by simp)
  have hs := integral_mono ((hi.const_mul (2*m)).sub hc) hj
    (fun t => by simpa only [Pi.sub_apply] using
      (show 2*m*q t-m^2 ≤ q t^2 by nlinarith only [sq_nonneg (m-q t)]))
  simp only [Pi.sub_apply] at hs
  rw [integral_sub (hi.const_mul _) hc,integral_const_mul,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ioc_of_le zero_le_one] at hs
  unfold m at hs
  linarith only [hs]

/-- A straight increment costs the squared length times the integral
of the squared operator norm along its segment. -/
theorem segment_square [CompleteSpace E] (hf : ContDiff ℝ ∞ f) (x z : Plane) :
    ‖f x-f (x+z)‖^2 ≤ ‖z‖^2 * ∫ t in Ioc (0:ℝ) 1, ‖fderiv ℝ f (x+t • z)‖^2 := by
  let g := fun (t : ℝ) => fderiv ℝ f (x+t • z)
  have hg : Continuous g := (hf.continuous_fderiv (by simp)).comp
    (show Continuous (fun t : ℝ => x+t • z) by fun_prop)
  have hh : Continuous (fun t => g t z) := hg.clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => f (x+t • z)) (g t z) t := by
    have ht : HasDerivAt (fun t : ℝ => x+t • z) z t := by
      simpa using ((hasDerivAt_id' t).smul_const z).const_add x
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) (hh.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,one_smul,zero_smul,add_zero] at he
  have hi : IntegrableOn (fun t => ‖g t z‖) (Ioc (0:ℝ) 1) :=
    hh.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : IntegrableOn (fun t => ‖g t‖) (Ioc (0:ℝ) 1) :=
    hg.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm := (norm_integral_le_integral_norm _).trans
    (integral_mono hi (hj.mul_const ‖z‖) (fun t => (g t).le_opNorm z))
  rw [integral_mul_const,mul_comm] at hm
  rw [norm_sub_rev,← he]
  refine (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (unit_square hg.norm) (sq_nonneg _)

end CNSAV.Domain
