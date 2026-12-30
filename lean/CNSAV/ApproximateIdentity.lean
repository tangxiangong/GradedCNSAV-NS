import CNSAV.KernelDifference
import CNSAV.KernelFree
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Strong convergence of the actual whole-plane mollifiers on mass and first derivatives. -/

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

/-- Continuity of translations on the full mass space, by continuity
of measure-preserving pullback in mathlib. -/
theorem shift_continuous (X : Whole E) : Continuous (fun t => shift E t X) := by
  let g : Plane → C(Plane,Plane) := fun t => ⟨fun z => z+t,continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g (by
    change Continuous (fun p : Plane × Plane => p.2+p.1)
    fun_prop)
  exact (continuous_const (y := X)).compMeasurePreservingLp hg
    (fun t => measurePreserving_add_right volume t) (by norm_num)

/-- Positive-radius smoothing operator. Its continuous extension
at radius zero is the identity on mass classes. -/
noncomputable def regularize (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) :
    Whole E →L[ℝ] Whole E :=
  if hp : 0 < s then (scaled_density hp).toKernel.operator E else .id ℝ _

/-- At positive radii this is the explicit scaled convolution. -/
theorem regularize_eq (hp : 0 < s) (X : Whole E) :
    regularize E s X=(scaled_density hp).toKernel.mass X := by
  rw [regularize,dif_pos hp]
  rfl

/-- Strong convergence in L², uniformly for radii small enough
for this fixed field. -/
theorem regularize_limit [CompleteSpace E] (X : Whole E) :
    Tendsto (fun s => regularize E s X) (𝓝[>] 0) (𝓝 X) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := (Metric.continuousAt_iff (a := 0)).mp (shift_continuous X).continuousAt
    (ε/2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hδ : Set.Iio δ ∈ 𝓝 (0 : ℝ))
    |> mem_nhdsWithin_of_mem_nhds] with s hs hsd
  have hp : 0 < s := hs
  rw [dist_comm,dist_eq_norm,regularize_eq hp]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (scaled_density hp).difference X (half_pos hε).le
  intro p hp'
  have hh := h (show dist p 0 < δ by rw [dist_zero_right]; exact hp'.trans_lt hsd)
  rw [shift_zero,dist_comm,dist_eq_norm] at hh
  exact hh.le

/-- The full-plane gradient commutes with the approximation
and tends to the original weak gradient. -/
theorem gradient_limit (hx : x ∈ wholeFirst.space) :
    Tendsto (fun s => wholeGradient (regularize Plane s x)) (𝓝[>] 0) (𝓝 (wholeGradient x)) := by
  apply (regularize_limit (wholeGradient x)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  rw [regularize_eq hp,regularize_eq hp,(scaled_density hp).commute hx]

/-- Simultaneous convergence in H¹ on the whole plane. -/
theorem regularize_first (hx : x ∈ wholeFirst.space) :
    Tendsto (fun s => wholeFirst.size (regularize Plane s x-x)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp (regularize_limit x)).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (gradient_limit hx))
  change Tendsto (fun s => ‖regularize Plane s x-x‖+‖wholeGradient (regularize Plane s x-x)‖) _ _
  simpa only [map_sub,add_zero] using h

end CNSAV.Domain
