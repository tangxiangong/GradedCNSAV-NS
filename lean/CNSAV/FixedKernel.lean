import CNSAV.DoubleCore
import CNSAV.KernelCore

/-! Compact approximation to a fixed smoothing of mass or first-order data. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}

/-- With fixed radius, H¹ input suffices for control of the higher
norm by commutation of both partial derivatives. -/
theorem kernel_high (hr : r ∈ Ioo (0:ℝ) 1) (a : Kernel k) (hx : x ∈ wholeFirst.space) :
    (wholeHigh r).size (a.mass x) ≤
      (weight k+2*(firstCost r*(weight k+derivativeWeight k)))*wholeFirst.size x := by
  have hg (j : Fin 2) : ‖wholePartial j x‖ ≤ wholeFirst.size x := by
    apply le_trans _ (show ‖wholeGradient x‖ ≤ wholeFirst.size x from
      le_add_of_nonneg_left (norm_nonneg _))
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(columnMap j).coeFn_compLp (wholeGradient x)] with z hz
    change ‖(columnMap j).compLp (wholeGradient x) z‖ ≤ _
    rw [hz]
    exact column_bound _ _
  have hw : 0 ≤ weight k := integral_nonneg fun _ => norm_nonneg _
  have hd := derivativeWeight_nonneg k
  have hc : 0 ≤ firstCost r := by unfold firstCost; positivity
  have he (j : Fin 2) : wholePartial j (a.mass x) ∈ (wholeLow r).space ∧
      (wholeLow r).size (wholePartial j (a.mass x)) ≤
        firstCost r*(weight k+derivativeWeight k)*wholeFirst.size x := by
    rw [partial_kernel a hx]
    obtain ⟨h,hb⟩ := kernel_low hr a (wholePartial j x)
    exact ⟨h,hb.trans (mul_le_mul_of_nonneg_left (hg _) (by positivity))⟩
  have hm : ‖x‖ ≤ wholeFirst.size x := le_add_of_nonneg_right (norm_nonneg _)
  apply (whole_characterization (a.gradient _).1 (fun j => (he j).1)).2.trans
  linarith only [(a.bound x).trans (mul_le_mul_of_nonneg_left hm hw),(he 0).2,(he 1).2]

/-- Smooth the compact approximants of the input at one fixed radius.
No bound on the cost of smoothing as its radius tends to zero is needed. -/
theorem kernel_dense {T U : ClassNorm (Whole Plane)} (a : Kernel k) {A : ℝ}
    (h : planeSmooth ≤ T.space) (hc : Core T planeSmooth)
    (hb : ∀ x ∈ T.space, U.size (a.mass x) ≤ A*T.size x)
    (hx : x ∈ T.space) {ε : ℝ} (hp : 0 < ε) :
    ∃ y ∈ planeSmooth, U.size (y-a.mass x) < ε := by
  obtain ⟨y,hy,he⟩ := hc x hx
  have ht := he.const_mul A
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  refine ⟨a.mass (y n),compact_kernel a (hy n),?_⟩
  rw [show a.mass (y n)-a.mass x=a.mass (y n-x) from
    (map_sub (a.operator Plane) (y n) x).symm]
  exact (hb _ (T.space.sub_mem (h (hy n)) hx)).trans_lt hn

end Upper

end CNSAV.Domain
