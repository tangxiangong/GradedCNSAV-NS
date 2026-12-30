import CNSAV.OpenPolynomial
import CNSAV.CellMeasure
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Finite interior quadrature, existence at every degree, and pointwise local exactness. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
variable {i j m n : ℕ} {x y a b : ℝ} {φ ψ : Plane → ℝ} {T : Triangle}
variable {k : ℕ}

/-- The usual definition of a degree-`k` real-arithmetic quadrature
formula on one physical element, using interior nodes. -/
structure Quadrature (T : Triangle) (k : ℕ) where
  /-- Finitely many nodes with their weights, including the Jacobian. -/
  weight : (interior T.cell) →₀ ℝ
  /-- Polynomial precision of the rule. -/
  exact : ∀ p, Polynomial k p →
    (∑ x ∈ weight.support, weight x*p x)=(∫ z in interior T.cell, p z)

/-- Finite numerical sum on a specified representative. -/
noncomputable def Quadrature.apply (q : Quadrature T k) (f : Plane → ℝ) :=
  ∑ x ∈ q.weight.support, q.weight x*f x

/-- Equality on every open-cell point suffices for exactness.
Equality of equivalence classes alone would not justify node evaluation. -/
theorem Quadrature.integrate (q : Quadrature T k)
    (hp : OpenPoly T n φ) (hn : n ≤ k) :
    q.apply φ=∫ z in interior T.cell, φ z := by
  obtain ⟨p,hp,he⟩ := hp.mono hn
  rw [apply,setIntegral_congr_fun isOpen_interior.measurableSet he,← q.exact _ hp]
  exact Finset.sum_congr rfl fun x _ => congrArg (q.weight x * ·) (he x.prop)

private def scalars (k : ℕ) : Submodule ℝ (Plane → ℝ) where
  carrier := {p | Polynomial k p}
  zero_mem' := (Polynomial.constant 0).mono (Nat.zero_le _)
  add_mem' hp hq := hp.add hq
  smul_mem' c _ hp := hp.scale c

private theorem scalars_finite (k : ℕ) : FiniteDimensional ℝ (scalars k) := by
  have hf : (LinearMap.range affineForm).FG := Module.Finite.iff_fg.mp inferInstance
  letI : FiniteDimensional ℝ ((LinearMap.range affineForm)^k : Submodule ℝ (Plane → ℝ)) :=
    Module.Finite.iff_fg.mpr (hf.pow k)
  exact Submodule.finiteDimensional_of_le (show scalars k ≤ (LinearMap.range affineForm)^k
    from fun _ hp => Polynomial.coefficients hp)

/-- Every nondegenerate triangle admits a finite interior rule of
the requested degree. In finite dimension the span of the evaluation
functionals contains the integral, by the double annihilator theorem. -/
theorem quadrature_exists (T : Triangle) (k : ℕ) : Nonempty (Quadrature T k) := by
  letI := scalars_finite k
  have hi (p : scalars k) : IntegrableOn p.val (interior T.cell) :=
    ((Polynomial.smooth p.prop).continuous.continuousOn.integrableOn_compact T.compact).mono_set
      interior_subset
  let I : Module.Dual ℝ (scalars k) := {
    toFun p := ∫ z in interior T.cell, p.val z
    map_add' p q := integral_add (hi p) (hi q)
    map_smul' a p := integral_const_mul a p.val }
  let E (x : interior T.cell) : Module.Dual ℝ (scalars k) := {
    toFun p := p.val x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let V := Submodule.span ℝ (range E)
  have hI : I ∈ V := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := V)]
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro p hp
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
      (Submodule.mem_dualCoannihilator _).mp hp (E ⟨x,hx⟩)
        (Submodule.subset_span (mem_range_self _))
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hI
  refine ⟨w,fun p hp => ?_⟩
  have he := LinearMap.congr_fun hw (⟨p,hp⟩ : scalars k)
  rw [Finsupp.sum,LinearMap.sum_apply] at he
  exact he

end CNSAV.FEM
