import CNSAV.ConcreteDilation
import CNSAV.HessianColumn

/-! Strong continuity on restriction to the polygon of a homothetic pullback. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- Sufficiently small positive dilation parameters lie in the working interval. -/
theorem inward_eventually : ∀ᶠ d : ℝ in 𝓝[>] 0, d ∈ Ioo (0:ℝ) (1/2) :=
  eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))

/-- Strong mass convergence of inward dilates, first on the smooth core
and then by contraction for any plane velocity. -/
theorem pull_limit (B : Radii Ω) (x : Whole Plane) :
    Tendsto (fun d => localize Ω Plane (scaleAt B.center (1-d)⁻¹ Plane x))
      (𝓝[>] 0) (𝓝 (localize Ω Plane x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,he⟩ := plane_dense x (ε/4) (by positivity)
  have h : Tendsto (fun d : ℝ => 2*B.b*d*wholeFirst.size y) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,zero_mul] using
      ((tendsto_const_nhds (x := 2*B.b)).mul ht).mul
        (tendsto_const_nhds (x := wholeFirst.size y))
  filter_upwards [inward_eventually,h.eventually (gt_mem_nhds (half_pos hε))] with d hd hδ
  let F := scaleAt B.center (1-d)⁻¹ Plane
  let L := localize Ω Plane
  have h₁ : ‖L x-L y‖ ≤ ε/4 := by
    rw [← map_sub]
    exact (localize_le _ _).trans he
  have h₂ : ‖L y-L (F y)‖ < ε/2 :=
    ((dilations B).bound hd (smooth_subset_first hy)).trans_lt hδ
  have h₃ : ‖L (F x)-L (F y)‖ ≤ ε/4 := by
    rw [← map_sub,← map_sub]
    exact (localize_le _ _).trans ((inward_mass B hd _).trans he)
  rw [dist_comm,dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub (L x) (L y) (L (F x))).trans_lt ?_
  rw [norm_sub_rev (L (F x))] at h₃
  linarith only [h₁,h₂,h₃,norm_sub_le_norm_sub_add_norm_sub (L y) (L (F y)) (L (F x))]

/-- The column operation commutes with restriction and pullback. -/
theorem pull_column (Ω : Polygon) (c : Plane) (hp : 0 < s) (G : Whole Tensor) (j : Fin 2) :
    (columnMap j).compLp (localize Ω Tensor (scaleAt c s Tensor G))=
      localize Ω Plane (scaleAt c s Plane ((columnMap j).compLp G)) := by
  apply Lp.ext
  refine EventuallyEq.trans ((columnMap j).coeFn_compLp (localize Ω Tensor (scaleAt c s Tensor G)))
    (EventuallyEq.trans ?_
    ((localize_ae Ω _).trans (ae_restrict_of_ae (scaleAt_ae c hp ((columnMap j).compLp G)))).symm)
  have h := (localize_ae Ω _).trans (ae_restrict_of_ae (scaleAt_ae c hp G))
  filter_upwards [h,ae_restrict_of_ae ((zoom_quasi c hp).ae_eq
    ((columnMap j).coeFn_compLp G))] with t ht he
  exact (congrArg (columnMap j) ht).trans he.symm

/-- Strong mass convergence for the tensor pullback, with no H¹
assumption on the gradient. -/
theorem tensor_limit (B : Radii Ω) (G : Whole Tensor) :
    Tendsto (fun d => localize Ω Tensor (scaleAt B.center (1-d)⁻¹ Tensor G))
      (𝓝[>] 0) (𝓝 (localize Ω Tensor G)) := by
  let F (d : ℝ) := localize Ω Tensor (scaleAt B.center (1-d)⁻¹ Tensor G)
  let L (j : Fin 2) (g : MatrixField Ω) := (injectColumn j).compLp ((columnMap j).compLp g)
  have h (j : Fin 2) : Tendsto (fun d => L j (F d)) (𝓝[>] 0) (𝓝 (L j (localize Ω Tensor G))) := by
    have he := pull_column Ω B.center zero_lt_one G j
    rw [scaleAt_one,scaleAt_one] at he
    unfold L
    rw [he]
    apply ((((injectColumn j).compLpL 2 (area Ω)).continuous.tendsto _).comp
      (pull_limit B ((columnMap j).compLp G))).congr'
    filter_upwards [inward_eventually] with d hd
    unfold F
    rw [pull_column Ω B.center (inv_pos.mpr (show 0 < 1-d by linarith [hd.2]))]
    rfl
  simpa only [L,column_identity] using (h 0).add (h 1)

end CNSAV.Domain
