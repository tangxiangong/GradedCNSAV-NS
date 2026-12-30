import CNSAV.TransportDifference

/-! For an H¹ advector, zero normal flux and zero divergence still imply vanishing work. The proof uses smooth approximation only in the transported slot. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
namespace Energy
variable (a : Gagliardo Ω (1/2) C)

include a

/-- Use the square of a compact test as a pressure test for the
unbounded advector. -/
theorem smooth_work (hu : u ∈ kernel Ω) (hv : v ∈ core Ω Plane) : transport u v v=0 := by
  obtain ⟨f,hf,rfl⟩ := core_rep hv
  have ht := hf.dot hf
  have hz := free_iff.mp hu.2 ht.mass ⟨_,ht.scalar_grad false⟩
  rw [ht.gradQ,L2.inner_def] at hz
  have h := integrable a hu.1 hf.mass hf.dir
  have he : transport u hf.mass hf.mass + transport u hf.mass hf.mass=0 := by
    unfold transport
    rw [← integral_add h h,hf.grad]
    refine (integral_congr_ae ?_).trans hz
    filter_upwards [hf.mass_ae,hf.jacobian.mass_ae,ht.nabla.mass_ae] with p hp hj hg
    rw [hp,hj,hg]
    exact transport_product hf.smooth hf.smooth p (u p)
  linarith only [he]

/-- Vanishing work for the full continuous energy space, with no
essential-supremum assumption on the advecting velocity. -/
theorem cancel (hu : u ∈ kernel Ω) (hv : v ∈ dir Ω) : transport u v v=0 := by
  obtain ⟨V,hV,hm,hg⟩ := trace_density Ω v hv
  have hd (n) := (core_strong Ω (hV n)).1
  have h₀ : Tendsto (fun n => transport u (V n-v) v) atTop (𝓝 0) := by
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul
      (normAt (1/2) u*normAt (1/2) v)
    rw [mul_zero] at ht
    refine squeeze_zero_norm (fun n => ?_) ht
    rw [Real.norm_eq_abs]
    simpa only [map_sub] using holder a hu.1 (V n-v) hv
  have h₁ : Tendsto (fun n => transport u (V n) (V n-v)) atTop (𝓝 0) := by
    have ht := ((four_limit a hd hv hm hg).const_mul (normAt (1/2) u)).mul hg.norm
    rw [mul_zero,zero_mul] at ht
    refine squeeze_zero_norm (fun n => ?_) ht
    rw [Real.norm_eq_abs]
    exact holder a hu.1 _ ((dir Ω).sub_mem (hd n) hv)
  have he : Tendsto (fun _ : ℕ => transport u v v) atTop (𝓝 0) := by
    have ht := (h₀.add h₁).neg
    rw [zero_add,neg_zero] at ht
    refine ht.congr fun n => ?_
    rw [middle_sub a hu.1 _ _ hv,right_sub a hu.1 _ (hd n) hv,smooth_work a hu (hV n)]
    ring
  exact tendsto_nhds_unique tendsto_const_nhds he

/-- Exact difference of two weak convective loads against the
velocity error. The second trilinear term cancels. -/
theorem difference (hu : u ∈ kernel Ω) (hv : v ∈ kernel Ω) :
    transport u u (u-v)-transport v v (u-v)=transport (u-v) u (u-v) := by
  have h := (dir Ω).sub_mem hu.1 hv.1
  have he := cancel a hv h
  rw [middle_sub a hv.1 _ _ h] at he
  rw [left_sub a hu.1 hv.1 _ h,sub_eq_zero.mp he]

end Energy

end CNSAV.Domain
