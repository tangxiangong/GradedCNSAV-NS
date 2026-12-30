import CNSAV.BubbleMoments
import CNSAV.Directional

/-! From vanishing Cartesian moments to annihilation of the full polynomial test space. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

/-- Integrability of continuous scalar fields on the open simplex. -/
theorem reference_integrable (h : Continuous φ) :
    IntegrableOn φ (interior reference) :=
  (h.continuousOn.integrableOn_compact compact_reference).mono_set interior_subset

/-- The scalar functional annihilates all monomials through degree `d`. -/
def Vanishes (d : ℕ) (φ : Plane → ℝ) :=
  ∀ i j, i+j ≤ d → (∫ z in interior reference, φ z*monomial i j z)=0

private theorem shift_linear (L : Plane →L[ℝ] ℝ) (hc : Continuous φ)
    (a : Vanishes (m+1) φ) : Vanishes m (φ*⇑L) := by
  intro i j h
  have e (z : Plane) :
      (φ*⇑L) z*monomial i j z=
        L (axis 0)*(φ z*monomial (i+1) j z)+L (axis 1)*(φ z*monomial i (j+1) z) := by
    have he : L z=z 0*L (axis 0)+z 1*L (axis 1) := by
      nth_rw 1 [← axis_expansion z]
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    simp only [Pi.mul_apply,he,monomial,pow_succ]
    ring
  simp_rw [e]
  have hi (i j) := reference_integrable (hc.mul (monomial_continuous i j))
  rw [integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _),
    integral_const_mul,integral_const_mul,a _ _ (by omega),a _ _ (by omega),
    mul_zero,mul_zero,zero_add]

/-- Multiplication by a polynomial of degree `k` consumes at most
`k` degrees of the available cancellation. -/
theorem Vanishes.shift (hf : FEM.Polynomial k ψ)
    (hc : Continuous φ) (a : Vanishes (m+k) φ) : Vanishes m (φ*ψ) := by
  induction hf generalizing m φ with
  | constant c =>
    intro i j h
    have e (z : Plane) : (φ*(fun _ : Plane => c)) z*monomial i j z=c*(φ z*monomial i j z) := by
      rw [Pi.mul_apply]; ring
    simp_rw [e]
    rw [integral_const_mul,a _ _ h,mul_zero]
  | linear L => exact shift_linear L hc a
  | add hf hg ih jh =>
    intro i j h
    have he (f : Plane → ℝ) (h : Continuous f) :
        IntegrableOn (fun z => (φ*f) z*monomial i j z) (interior reference) :=
      reference_integrable ((hc.mul h).mul (monomial_continuous i j))
    rw [mul_add]
    simp only [Pi.add_apply,add_mul]
    rw [integral_add (he _ hf.smooth.continuous) (he _ hg.smooth.continuous),
      ih hc a i j h,jh hc a i j h,zero_add]
  | mul hf _ ih jh =>
    rw [← mul_assoc]
    apply jh (hc.mul hf.smooth.continuous)
    apply ih hc
    intro i j hij
    exact a _ _ (by omega)
  | mono _ h ih => exact ih hc fun i j hi => a _ _ (by omega)

/-- The actual barycentric bubble is orthogonal to every quadratic,
including all derivatives of the MINI cubic velocity tests. -/
theorem bubble_orthogonal (hf : FEM.Polynomial 2 ψ) :
    (∫ z in interior reference, alternating z*ψ z)=0 := by
  have h := Vanishes.shift (m := 0) hf alternating_poly.smooth.continuous
    (show Vanishes (0+2) alternating from bubble_monomial) 0 0 (by decide)
  simpa [monomial] using h

end CNSAV.Experiment
