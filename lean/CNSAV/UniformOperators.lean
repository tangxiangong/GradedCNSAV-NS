import CNSAV.Refinement
import Mathlib.Topology.UniformSpace.Ascoli

/-! Convergence on a dense subspace, moving arguments and compact subsets for a uniformly bounded sequence of operators. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {C : ℝ}
    {A : ℕ → E →L[ℝ] F} {B : E →L[ℝ] F} {x : E} {X : ℕ → E}

/-- A common bound on operator norms gives equicontinuity on the
entire space, with no finite-dimensional restriction. -/
theorem equi_of_opNorm (h : ∀ i, ‖A i‖ ≤ C) :
    Equicontinuous (fun i x => A i x) :=
  ((NormedSpace.equicontinuous_TFAE A).out 5 1).mp (show ∃ C, ∀ i, ‖A i‖ ≤ C from ⟨C,h⟩)

/-- Convergence at every point of the closure from test values only. -/
theorem closed_convergence {S : Set E} (h : ∀ i, ‖A i‖ ≤ C)
    (ht : ∀ y ∈ S, Tendsto (fun i => A i y) atTop (𝓝 (B y)))
    (hx : x ∈ closure S) : Tendsto (fun i => A i x) atTop (𝓝 (B x)) :=
  (equi_of_opNorm h x).tendsto_of_mem_closure (B.continuous.continuousWithinAt) ht hx

/-- The test may vary strongly while the operators converge
pointwise at its limit. -/
theorem varying_test (h : ∀ i, ‖A i‖ ≤ C)
    {y : F} (ht : Tendsto (fun i => A i x) atTop (𝓝 y))
    (hx : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun i => A i (X i)) atTop (𝓝 y) := by
  have hb := (tendsto_iff_norm_sub_tendsto_zero.mp hx).const_mul C
  rw [mul_zero] at hb
  have h₀ : Tendsto (fun i => A i (X i-x)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => ((A i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))) hb
  simpa only [map_sub,sub_add_cancel,zero_add] using h₀.add ht

/-- Pointwise convergence on a compact set is uniform there. -/
theorem compact_convergence {S : Set E} (h : ∀ i, ‖A i‖ ≤ C)
    (hs : IsCompact S) (f : E → F)
    (ht : ∀ y ∈ S, Tendsto (fun i => A i y) atTop (𝓝 (f y))) :
    TendstoUniformlyOn (fun i x => A i x) f atTop S := by
  letI := isCompact_iff_compactSpace.mp hs
  have he : Equicontinuous (fun i (x : S) => A i x) :=
    fun x => (equicontinuousAt_restrict_iff (fun i y => A i y) x).mpr
      ((equi_of_opNorm h).equicontinuousOn S x x.prop)
  have hall := (he.tendsto_uniformFun_iff_pi atTop (fun x : S => f x)).mpr
    (tendsto_pi_nhds.mpr fun x => ht x x.prop)
  have hu : TendstoUniformly (fun i (x : S) => A i x) (fun x : S => f x) atTop :=
    UniformFun.tendsto_iff_tendstoUniformly.mp hall
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr hu

end CNSAV.Domain
