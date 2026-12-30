import CNSAV.TensorMass
import Mathlib.Analysis.Normed.Module.WeakDual

/-! The bounded test gradient as an element of the dual of integrable tensor fields. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {C : ℝ} {G : ℕ → MatrixField Ω} {W : Lp Tensor 1 (area Ω)}

/-- Frobenius contraction as a continuous L¹ test functional.
Only gradients certified essentially bounded are used. -/
noncomputable def tensorFunctional (g : MatrixField Ω) :
    Lp Tensor 1 (area Ω) →L[ℝ] ℝ :=
  tensorPair Ω (asBounded Ω Tensor g)

/-- The same element of the dual equipped with its weak-star topology. -/
noncomputable def tensorDual (g : MatrixField Ω) : WeakDual ℝ (Lp Tensor 1 (area Ω)) :=
  StrongDual.toWeakDual (tensorFunctional g)

/-- The operator norm inherits a uniform bound from the essential
supremum of the tensor. -/
theorem tensorFunctional_bound (hg : g ∈ finiteAt Ω Tensor 0) (hc : normAt 0 g ≤ C) :
    ‖tensorFunctional g‖ ≤ ‖tensorPair Ω‖*C := by
  have he : ‖asBounded Ω Tensor g‖=normAt 0 g := by
    rw [Lp.norm_def,eLpNorm_congr_ae (asBounded_ae hg),normAt,index_zero]
  exact ((tensorPair Ω).le_opNorm _).trans (mul_le_mul_of_nonneg_left (he.le.trans hc)
    (norm_nonneg _))

/-- On finite-volume simple functions the L¹ pairing agrees with
the Hilbert L² inner product. -/
theorem simple_pair (hg : g ∈ finiteAt Ω Tensor 0)
    (F : Lp.simpleFunc Tensor 1 (area Ω)) :
    let J := Lp.simpleFunc.toSimpleFunc F
    tensorFunctional g F=⟪(J.memLp_of_isFiniteMeasure 2 (area Ω)).toLp J,g⟫ := by
  intro J
  rw [tensorFunctional,tensorPair_integral hg,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun F,
    (J.memLp_of_isFiniteMeasure 2 (area Ω)).coeFn_toLp] with x hx hy
  exact congrArg (fun y : Tensor => ⟪y,g x⟫) (hx.symm.trans hy.symm)

/-- Strong L² convergence gives the dual limit on the full
simple-function test space. -/
theorem simple_limit (hg : g ∈ finiteAt Ω Tensor 0)
    (hb : ∀ i, G i ∈ finiteAt Ω Tensor 0) (ht : Tendsto G atTop (𝓝 g))
    (F : Lp.simpleFunc Tensor 1 (area Ω)) :
    Tendsto (fun i => tensorFunctional (G i) F) atTop (𝓝 (tensorFunctional g F)) := by
  simp_rw [fun i => simple_pair (hb i) F,simple_pair hg F]
  exact tendsto_const_nhds.inner ht

end CNSAV.Domain
