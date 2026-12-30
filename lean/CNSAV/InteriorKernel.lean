import CNSAV.ApproximateIdentity
import CNSAV.Directional
import CNSAV.PartialCongruence
import CNSAV.MassDominated

/-! Local convolution on a convex open set with no boundary regularity assumption. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {O : Set Plane} {s : ℝ} {k : Plane → ℝ} {X : Whole ℝ} {x y : Plane}

/-- Centers at which reflection of any kernel of radius at most
`s` produces a test supported inside `O`. -/
def buffered (O : Set Plane) (s : ℝ) := {x | ∀ z : Plane, ‖z‖ ≤ s → x-z ∈ O}

/-- All points in the open set are admissible centers at sufficiently small radii. -/
theorem buffered_eventually (ho : IsOpen O) (hx : x ∈ O) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), x ∈ buffered O t := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with t ht
  intro z hz
  apply h
  rw [Metric.mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
  exact hz.trans_lt ht

/-- The same segment can be used for every sufficiently small kernel. -/
theorem buffered_convex (hc : Convex ℝ O) (s : ℝ) : Convex ℝ (buffered O s) := by
  intro x hx y hy a b ha hb hab z hz
  have he : (a • x+b • y)-z=a • (x-z)+b • (y-z) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  rw [he]
  exact hc (hx z hz) (hy z hz) ha hb hab

/-- Reflected mollifier as an admissible test on a smaller domain. -/
theorem Mollifier.test_on (a : Mollifier s k) (hx : x ∈ buffered O s) :
    TestOn O (fun z => k (x-z)) := by
  have h := a.toKernel.reflection x
  refine ⟨h.1,h.2.1,?_⟩
  have he : tsupport (fun z => k (x-z)) ⊆ {z | ‖x-z‖ ≤ s} :=
    closure_minimal (fun z hz => a.radius _ hz)
      (isClosed_le (continuous_const.sub continuous_id).norm continuous_const)
  intro z hz
  simpa using hx (x-z) (he hz)

/-- The convolution of an L² field with vanishing weak gradient is
constant as long as the whole kernel stays inside the convex set. -/
theorem Mollifier.equal_on (a : Mollifier s k) (hc : Convex ℝ O)
    (hz : ∀ j : Fin 2, Partial O (axis j) X 0)
    (hx : x ∈ buffered O s) (hy : y ∈ buffered O s) :
    convolve k X x=convolve k X y := by
  have he (t) (ht : t ∈ buffered O s) (j : Fin 2) :
      fderiv ℝ (convolve k X) t (axis j)=0 := by
    rw [a.toKernel.derivative,convolve_swap]
    have h := hz j _ (a.test_on ht)
    simp only [Pi.zero_apply,mul_zero,integral_zero,a.toKernel.reflection_derivative,
      neg_mul,integral_neg,neg_neg] at h
    exact h.symm
  have hf (t) (ht : t ∈ buffered O s) : ‖fderiv ℝ (convolve k X) t‖ ≤ (0:ℝ) := by
    apply norm_le_zero_iff.mpr
    ext v
    rw [scalar_direction,he t ht,he t ht]
    simp
  have h := (buffered_convex hc s).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (a.toKernel.smoothing X).differentiable (by simp) t) hf hy hx
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at h
  exact h

end CNSAV.Domain
