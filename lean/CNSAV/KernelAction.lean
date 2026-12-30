import CNSAV.SmoothConvolution
import CNSAV.EssentialSupport
import Mathlib.Topology.MetricSpace.Thickening

/-! Linearity and support of smoothing by scalar kernels. -/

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
variable {k l : Plane → ℝ} {X Y : Whole E}
variable (a : Kernel k)
include a

/-- Integrability with the kernel evaluated at the translated argument. -/
theorem Kernel.integrable_swap (X : Whole E) (t : Plane) :
    Integrable (fun p => k (t-p) • X p) :=
  (a.compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) a.smooth.continuous
    ((Lp.memLp X).locallyIntegrable (by norm_num)) t).integrable_swap

/-- Convolution acts linearly on the L² equivalence classes. -/
noncomputable def Kernel.operator (a : Kernel k) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Whole E →L[ℝ] Whole E := by
  let L : Whole E →ₗ[ℝ] Whole E :=
    { toFun := a.mass
      map_add' := by
        intro x y
        apply Lp.ext
        refine (a.mass_ae _).trans (EventuallyEq.trans ?_
          (((a.mass_ae x).add (a.mass_ae y)).symm.trans (Lp.coeFn_add _ _).symm))
        filter_upwards with t
        rw [Pi.add_apply,convolve_swap,convolve_swap,convolve_swap,
          ← integral_add (a.integrable_swap x t) (a.integrable_swap y t)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add x y] with p he
        rw [he,Pi.add_apply,smul_add]
      map_smul' := by
        intro c x
        apply Lp.ext
        refine (a.mass_ae _).trans (EventuallyEq.trans ?_
          (((a.mass_ae x).symm.const_smul c).trans (Lp.coeFn_smul _ _).symm))
        filter_upwards with t
        rw [Pi.smul_apply,convolve_swap,convolve_swap,← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c x] with p he
        rw [he,Pi.smul_apply,smul_comm] }
  exact L.mkContinuous (weight k) a.bound

/-- Differentiating the scalar kernel in a fixed direction produces
another smooth compact convolution kernel. -/
theorem Kernel.along (t : Plane) : Kernel (fun p => fderiv ℝ k p t) :=
  ⟨(a.smooth.fderiv_right (by simp)).clm_apply contDiff_const,a.compact.fderiv_apply ℝ t⟩

open Metric

/-- Convolution has essential support in the original support plus
the closed ball containing the support of the kernel. -/
theorem Kernel.support_sum (x : Whole Plane) {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ p, k p ≠ 0 → ‖p‖ ≤ R) {t : Plane} (ht : t ∈ carrier (a.mass x)) :
    ∃ y ∈ carrier x, ∃ z : Plane, ‖z‖ ≤ R ∧ y+z=t := by
  have hs : carrier (a.mass x) ⊆ cthickening R (carrier x) := by
    apply carrier_subset isClosed_cthickening
    filter_upwards [a.mass_ae x] with t ht hn
    rw [ht,convolve_swap]
    apply integral_eq_zero_of_ae
    filter_upwards [carrier_ae x] with y hy
    by_cases h₀ : k (t-y)=0
    · rw [h₀,zero_smul]; rfl
    have he : y ∉ carrier x := fun hi => hn (mem_cthickening_of_dist_le t y R _ hi
      (by rw [dist_eq_norm]; exact h _ h₀))
    rw [hy he,smul_zero]
    rfl
  have hm := hs ht
  rw [cthickening_eq_biUnion_closedBall _ hr,(closed_carrier _).closure_eq] at hm
  obtain ⟨y,hy,ht⟩ := mem_iUnion₂.mp hm
  exact ⟨y,hy,t-y,by rw [← dist_eq_norm]; exact mem_closedBall.mp ht,add_sub_cancel _ _⟩

end CNSAV.Domain
