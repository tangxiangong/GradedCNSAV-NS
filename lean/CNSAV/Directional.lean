import CNSAV.CellDifferential

/-! From the two coordinate weak derivatives to every direction of the weak gradient. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ : Plane → ℝ} {x : Plane}

/-- Reconstruct a point of the plane from its two coordinates. -/
theorem axis_expansion (x : Plane) : x 0 • axis 0+x 1 • axis 1=x := by
  ext i
  fin_cases i <;> simp [axis]

/-- Directional derivative of a test as a linear combination. -/
theorem scalar_direction (φ : Plane → ℝ) (z x : Plane) :
    fderiv ℝ φ z x=x 0*fderiv ℝ φ z (axis 0)+x 1*fderiv ℝ φ z (axis 1) := by
  nth_rw 1 [← axis_expansion x]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

/-- Split the integral of a linear combination of two integrable
scalar functions, preserving the prescribed coefficients. -/
theorem integrate_two (f g : Plane → ℝ) (a b : ℝ)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ z, a*f z+b*g z)=a*(∫ z, f z)+b*∫ z, g z := by
  rw [integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]

/-- The action of the weak gradient gives the directional
derivative of each component in the interior of the polygon. -/
theorem grad_direction (hu : u ∈ first Ω) (i : Fin 2) (x : Plane) :
    Partial Ω.region x (fun z => rep u z i) (fun z => multiply x (rep (grad Ω u) z) i) := by
  intro φ ht
  let a (j : Fin 2) (z : Plane) := φ z*rep (grad Ω u) z (i,j)
  let b (j : Fin 2) (z : Plane) := fderiv ℝ φ z (axis j)*rep u z i
  have ha (j) : Integrable (a j) :=
    (coord_integrable _ _).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      ht.1.continuous ht.2.1
  have hb (j) : Integrable (b j) :=
    (coord_integrable _ _).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      ((ht.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (ht.2.1.fderiv_apply ℝ _)
  have he (j) : (∫ z, a j z)= -(∫ z, b j z) := grad_partial hu i j _ ht
  have hl (z) : φ z*multiply x (rep (grad Ω u) z) i=x 0*a 0 z+x 1*a 1 z := by
    rw [multiply_apply]; unfold a; ring
  have hr (z) : fderiv ℝ φ z x*rep u z i=x 0*b 0 z+x 1*b 1 z := by
    rw [scalar_direction]; unfold b; ring
  simp only [hl,hr]
  rw [integrate_two _ _ _ _ (ha _) (ha _),integrate_two _ _ _ _ (hb _) (hb _),he,he]
  ring

/-- The unflattened matrix is a weak derivative with values in
the space of continuous linear maps. -/
theorem gradient_weak (hu : u ∈ first Ω) :
    WeakDerivative Ω.region (rep u) (fun z => action.flip (rep (grad Ω u) z)) := by
  apply weak_iff.mpr
  intro φ ht x
  have h₁ := ((action x).integrable_comp (rep_integrable (grad Ω u))).locallyIntegrable
    |>.integrable_smul_left_of_hasCompactSupport ht.1.continuous ht.2.1
  have h₂ := (rep_integrable u).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    ((ht.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := x)))
    (ht.2.1.fderiv_apply ℝ x)
  ext i
  let L := EuclideanSpace.proj (𝕜 := ℝ) i
  change L (∫ z, φ z • action x (rep (grad Ω u) z))=
    L (-(∫ z, fderiv ℝ φ z x • rep u z))
  rw [map_neg,← L.integral_comp_comm h₁,← L.integral_comp_comm h₂]
  simp only [map_smul,smul_eq_mul]
  exact grad_direction hu i x _ ht

end CNSAV.Domain
