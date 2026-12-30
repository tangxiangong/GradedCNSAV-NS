import CNSAV.ModulusRadius

/-! Signed convolution against a difference controlled by the local translation modulus. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}

/-- Every compactly supported directional kernel derivative has zero mass. -/
theorem zero_integral (a : Kernel k) (t : Plane) :
    (∫ p, fderiv ℝ k p t) = 0 := by
  have h := classical_partial (O := univ) (f := fun _ => (1:ℝ)) contDiff_const
    t k ⟨a.smooth,a.compact,subset_univ _⟩
  simpa using h.symm

/-- The exact signed smoothing error including the mass of the kernel. -/
theorem signed (a : Kernel k) (x : Whole Plane) (z : Plane) :
    (∫ p, k p • delta x p z)=(∫ p, k p) • x z-convolve k x z := by
  simp only [delta,smul_sub]
  rw [integral_sub (a.integrable.smul_const _) (a.at_point x z),integral_smul_const,
    convolve_apply]

/-- A kernel bounded by `M` and supported on the radius-`s` disk
controls the full L² error by the disk integral, with its L¹ weight. -/
theorem signed_error (a : Kernel k) (x : Whole Plane) (hb : ∀ p, ‖k p‖ ≤ M)
    (hs : ∀ p, k p ≠ 0 → ‖p‖ ≤ s) :
    ‖(∫ p, k p) • x-a.mass x‖^2 ≤ weight k*(M*disk x s) := by
  let y := (∫ p, k p) • x-a.mass x
  have hu := kernel_square_integrable a.integrable a.smooth.continuous.stronglyMeasurable
    (delta_measurable x) (delta_mem x) (fun p _ => delta_bound x p)
  have hi : Integrable (fun z => weight k*∫ p, ‖k p‖*‖delta x p z‖^2) :=
    hu.integral_prod_right.const_mul _
  have hg : (∫ z, ‖y z‖^2) ≤ ∫ z, weight k*∫ p, ‖k p‖*‖delta x p z‖^2 := by
    refine integral_mono_ae (mass_integrable (Lp.memLp y)) hi ?_
    filter_upwards [hu.prod_left_ae,Lp.coeFn_sub ((∫ p, k p) • x) (a.mass x),
      Lp.coeFn_smul (∫ p, k p) x,a.mass_ae x] with z hz hy ht he
    rw [show y z=_ from hy,Pi.sub_apply,ht,Pi.smul_apply,he,← signed a x z]
    refine weighted_square (u := fun p => delta x p z) a.integrable ?_ hz
    simp only [delta,smul_sub]
    exact (a.integrable.smul_const _).sub (a.at_point _ _)
  rw [← l2_square (Lp.memLp y),Lp.toLp_coeFn,integral_const_mul,
    ← integral_integral_swap (f := fun p z => ‖k p‖*‖delta x p z‖^2) hu] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg fun _ => norm_nonneg _))
  rw [disk,← integral_indicator measurableSet_closedBall,← integral_const_mul]
  refine integral_mono hu.integral_prod_left
    (((disk_finite x s).integrable_indicator measurableSet_closedBall).const_mul _) ?_
  intro p
  change (∫ z, ‖k p‖*‖delta x p z‖^2) ≤ M * (closedBall (0:Plane) s).indicator (modulus x) p
  rw [integral_const_mul]
  by_cases h : p ∈ closedBall (0:Plane) s
  · rw [indicator_of_mem h]
    exact mul_le_mul_of_nonneg_right (hb _) (modulus_nonneg _ _)
  have hk : k p=0 := by
    by_contra hn
    exact h (by simpa [mem_closedBall] using hs p hn)
  rw [indicator_of_notMem h,hk,norm_zero,zero_mul,mul_zero]

end Upper

end CNSAV.Domain
