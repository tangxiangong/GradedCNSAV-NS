import CNSAV.TensorTests
import CNSAV.UniformOperators

/-! Weak-star convergence of the projected test gradients in the L¹ dual and passage to varying integrable stresses. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {C : ℝ} {G : ℕ → MatrixField Ω} {W : Lp Tensor 1 (area Ω)}

/-- A uniform essential bound and strong convergence of second
moments imply weak-star convergence, tested against every L¹
matrix. Density uses the finite-measure simple functions. -/
theorem tensor_weak_star (hg : g ∈ finiteAt Ω Tensor 0)
    (hb : ∀ i, G i ∈ finiteAt Ω Tensor 0 ∧ normAt 0 (G i) ≤ C)
    (ht : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun i => tensorDual (G i)) atTop (𝓝 (tensorDual g)) := by
  apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
  intro F
  have hc := Lp.simpleFunc.denseRange (μ := area Ω) (E := Tensor)
    (by norm_num : (1:ℝ≥0∞) ≠ ⊤)
  refine closed_convergence (B := tensorFunctional g)
    (fun i => tensorFunctional_bound (hb i).1 (hb i).2) ?_ (hc F)
  rintro _ ⟨y,rfl⟩
  exact simple_limit hg (fun i => (hb i).1) ht y

/-- Weak-star convergence and a uniform operator bound permit the
stress to vary in the strong L¹ norm at the same time. -/
theorem tensor_pair_limit {W' : ℕ → Lp Tensor 1 (area Ω)}
    (hb : ∀ i, G i ∈ finiteAt Ω Tensor 0 ∧ normAt 0 (G i) ≤ C)
    (ht : Tendsto (fun i => tensorDual (G i)) atTop (𝓝 (tensorDual g)))
    (hw : Tendsto W' atTop (𝓝 W)) :
    Tendsto (fun i => tensorFunctional (G i) (W' i)) atTop (𝓝 (tensorFunctional g W)) :=
  varying_test (fun i => tensorFunctional_bound (hb i).1 (hb i).2)
    (tendsto_iff_forall_eval_tendsto_topDualPairing.mp ht W) hw

/-- The duality argument is uniform on compact sets of stresses. -/
theorem compact_tensor_limit {S : Set (Lp Tensor 1 (area Ω))}
    (hb : ∀ i, G i ∈ finiteAt Ω Tensor 0 ∧ normAt 0 (G i) ≤ C)
    (ht : Tendsto (fun i => tensorDual (G i)) atTop (𝓝 (tensorDual g)))
    (hs : IsCompact S) :
    TendstoUniformlyOn (fun i F => tensorFunctional (G i) F) (tensorFunctional g) atTop S :=
  compact_convergence (fun i => tensorFunctional_bound (hb i).1 (hb i).2) hs _
    (fun F _ => tendsto_iff_forall_eval_tendsto_topDualPairing.mp ht F)

end CNSAV.Domain
