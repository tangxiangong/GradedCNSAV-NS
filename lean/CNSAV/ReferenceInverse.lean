import CNSAV.ReferencePolynomial
import CNSAV.FiniteControl

/-! Polynomial inverse estimates on the fixed open reference triangle. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {Ω : Polygon} {n k : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {ι : Type*} [Fintype ι]
    {p q : Plane → EuclideanSpace ℝ ι}

/-- The classical derivative of a polynomial that is zero in
the mass space also vanishes on the reference interior. -/
theorem refDerivative_zero {z : polynomialFields ι k} (h : refMass ι k z=0) :
    refDerivative ι k z=0 := by
  have ha : refDerivative ι k z =ᵐ[volume.restrict (interior reference)] fderiv ℝ z.val :=
    (compact_mass compact_reference
      ((PolyField.smooth z.prop).continuous_fderiv (by simp))).coeFn_toLp
  apply Lp.ext
  refine ha.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  have he : z.val =ᶠ[𝓝 x] (fun _ => 0) :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hx) fun _ hy => refMass_zero h hy
  rw [he.fderiv_eq,fderiv_fun_const]

/-- A constant controlling the pointwise and differential inverse
inequalities. The parameter ι is the finite set of components. -/
structure ReferenceBound (ι : Type*) [Fintype ι] (k : ℕ) (C : ℝ) : Prop where
  /-- Positive common constant. -/
  one : 1 ≤ C
  /-- Pointwise control inside the reference triangle. -/
  value : ∀ p : Plane → EuclideanSpace ℝ ι, PolyField k p → ∀ x ∈ interior reference,
    ‖p x‖^2 ≤ C^2*(∫ y in interior reference, ‖p y‖^2)
  /-- First derivative control in L² with operator norm on derivatives. -/
  gradient : ∀ p : Plane → EuclideanSpace ℝ ι, PolyField k p →
    (∫ x in interior reference, ‖fderiv ℝ p x‖^2) ≤ C^2*(∫ x in interior reference, ‖p x‖^2)

/-- The constant exists for each fixed component set and degree,
without any geometric or discretization parameters. -/
theorem reference_bound (ι : Type*) [Fintype ι] (k : ℕ) :
    ∃ C, ReferenceBound ι k C := by
  letI := polynomialFields_finite ι k
  obtain ⟨a,ha,h⟩ := finite_control (refMass ι k) (refValue ι k) (by
    intro z hz
    apply ContinuousMap.ext
    intro x
    exact (refMass_zero hz).closure (PolyField.smooth z.prop).continuous continuous_zero x.prop)
  obtain ⟨b,_,g⟩ := finite_control (refMass ι k) (refDerivative ι k)
    (fun _ => refDerivative_zero)
  refine ⟨max a b,ha.trans (le_max_left _ _),?_,?_⟩
  · intro p hp x hx
    let z : polynomialFields ι k := ⟨p,hp⟩
    have hn : ‖p x‖ ≤ max a b*‖refMass ι k z‖ :=
      ((refValue ι k z).norm_coe_le_norm ⟨x,subset_closure hx⟩).trans
        ((h z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    rw [← l2_square (compact_mass compact_reference hp.smooth.continuous),← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hn _
  · intro p hp
    let z : polynomialFields ι k := ⟨p,hp⟩
    rw [← l2_square (compact_mass compact_reference hp.smooth.continuous),
      ← l2_square (compact_mass compact_reference (hp.smooth.continuous_fderiv (by simp))),
      ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((g z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) 2

end CNSAV.FEM
