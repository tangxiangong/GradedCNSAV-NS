import CNSAV.PolynomialDimension

/-! Exact degree drop under differentiation and coefficients of affine scalars. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff

variable {Ω : Polygon} {n k l : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {f g : Plane → ℝ} {u v : Plane → Plane}
open scoped RealInnerProductSpace

/-- A zero-degree polynomial is a constant function. -/
theorem Polynomial.degree_zero (hf : Polynomial 0 f) : ∃ c, f=fun _ => c := by
  have h := hf.coefficients
  rw [pow_zero] at h
  obtain ⟨c,hc⟩ := Submodule.mem_one.mp h
  exact ⟨c,hc.symm⟩

/-- The derivative of a polynomial has degree at most one less.
The two zero-factor cases avoid underflow in the natural indices. -/
theorem Polynomial.drop (hf : Polynomial k f) (y : Plane) {m : ℕ} (hm : k ≤ m+1) :
    Polynomial m (fun x => fderiv ℝ f x y) := by
  induction hf generalizing m with
  | constant c =>
    simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.zero_apply]
    exact (constant _).mono (Nat.zero_le _)
  | linear L =>
    simp only [ContinuousLinearMap.fderiv]
    exact (constant _).mono (Nat.zero_le _)
  | add hf hg a b =>
    have h₁ := hf.smooth.differentiable (by simp)
    have h₂ := hg.smooth.differentiable (by simp)
    simp only [fderiv_add (h₁ _) (h₂ _),ContinuousLinearMap.add_apply]
    exact (a hm).add (b hm)
  | @mul k l f g hf hg a b =>
    have h₁ := hf.smooth.differentiable (by simp)
    have h₂ := hg.smooth.differentiable (by simp)
    simp only [fderiv_mul (h₁ _) (h₂ _),ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    apply Polynomial.add
    · by_cases hl : l=0
      · subst l
        obtain ⟨c,rfl⟩ := hg.degree_zero
        simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,mul_zero]
        exact (constant _).mono (Nat.zero_le _)
      · exact (hf.mul (b (m := l-1) (by omega))).mono (by omega)
    · by_cases hk : k=0
      · subst k
        obtain ⟨c,rfl⟩ := hf.degree_zero
        simp only [fderiv_fun_const,Pi.zero_apply,ContinuousLinearMap.zero_apply,mul_zero]
        exact (constant _).mono (Nat.zero_le _)
      · exact (hg.mul (a (m := k-1) (by omega))).mono (by omega)
  | mono _ h a => exact a (h.trans hm)

/-- Affine coefficients in the Euclidean inner-product convention
of the pressure test space. -/
theorem Polynomial.affine (hf : Polynomial 1 f) :
    ∃ a : Plane, ∃ c : ℝ, f=fun x => ⟪a,x⟫+c := by
  have h := hf.coefficients
  rw [pow_one] at h
  obtain ⟨⟨c,L⟩,rfl⟩ := h
  refine ⟨(InnerProductSpace.toDual ℝ Plane).symm L.toContinuousLinearMap,c,?_⟩
  funext x
  rw [InnerProductSpace.toDual_symm_apply,add_comm]
  rfl

end CNSAV.FEM
