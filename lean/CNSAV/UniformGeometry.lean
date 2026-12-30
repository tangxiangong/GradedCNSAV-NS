import CNSAV.LocalInverse

/-! Common auxiliary constants for the planar inverse estimates. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {Ω : Polygon} {n k : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {ι : Type*} [Fintype ι]
    {p q : Plane → EuclideanSpace ℝ ι}
variable {κ C : ℝ}

/-- One enlarged constant can be used for vector and tensor polynomials
of degree at most six, regardless of the element or the mesh size. -/
structure PolynomialConstant (C : ℝ) : Prop where
  /-- Velocity and nonlinear product. -/
  vector : ReferenceBound (Fin 2) 6 C
  /-- Gradient. -/
  tensor : ReferenceBound (Fin 2 × Fin 2) 6 C

/-- Enlarge either reference constant. -/
theorem ReferenceBound.enlarge (b : ReferenceBound ι k C) (h : C ≤ A) :
    ReferenceBound ι k A := by
  have hh (p : Plane → EuclideanSpace ℝ ι) :
      C^2*(∫ x in interior reference, ‖p x‖^2) ≤ A^2*(∫ x in interior reference, ‖p x‖^2) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans b.one) h _)
      (integral_nonneg fun _ => sq_nonneg _)
  exact ⟨b.one.trans h,fun p hp _ hx => (b.value p hp _ hx).trans (hh p),
    fun p hp => (b.gradient p hp).trans (hh p)⟩

/-- Choose the constant once on the fixed reference triangle. -/
theorem polynomial_constant : ∃ C, PolynomialConstant C := by
  obtain ⟨a,ha⟩ := reference_bound (Fin 2) 6
  obtain ⟨b,hb⟩ := reference_bound (Fin 2 × Fin 2) 6
  exact ⟨max a b,ha.enlarge (le_max_left _ _),hb.enlarge (le_max_right _ _)⟩

/-- The original geometric shape constant and the larger analytical
constant are distinguished to avoid any circular choice. -/
structure Geometry (mesh : Triangulation Ω n h A) (κ C : ℝ) : Prop where
  /-- Actual shape estimates at the original family constant. -/
  shape : ∀ i, (mesh.elem i).Shape h κ
  /-- The constant on the single reference triangle. -/
  reference : PolynomialConstant C
  /-- Analytical constant large enough for inverse estimates. -/
  inverse : 2*κ*C ≤ A

/-- Positivity of the original shape constant follows from any element. -/
theorem Geometry.one (g : Geometry mesh κ C) : 1 ≤ κ := by
  obtain ⟨i,_⟩ := mesh.largest
  exact (g.shape i).one

/-- Positive mesh size is a consequence of nondegeneracy. -/
theorem Triangulation.pos (mesh : Triangulation Ω n h A) : 0 < h := by
  obtain ⟨i,_⟩ := mesh.largest
  exact (mesh.shape i).pos

/-- Reuse exactly the same conforming triangulation after enlarging
the constant. The diameter and the numbering remain unchanged. -/
def Triangulation.enlarge (mesh : Triangulation Ω n h κ) (ha : κ ≤ A) :
    Triangulation Ω n h A :=
  { mesh with
    shape := fun i => by
      have s := mesh.shape i
      have ht := s.pos
      have hκ := zero_lt_one.trans_le s.one
      exact ⟨ht,s.one.trans ha,fun x y => (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left ht.le hκ ha) (norm_nonneg _)).trans (s.lower x y),
        fun x y => (s.upper x y).trans (by gcongr),
        s.area.trans (by gcongr)⟩ }

/-- The enlarged triangulation satisfies the two sets of shape
bounds for arbitrary larger analytical constants. -/
theorem Triangulation.geometry (mesh : Triangulation Ω n h κ) (ha : κ ≤ A)
    (ref : PolynomialConstant C) (hi : 2*κ*C ≤ A) :
    Geometry (mesh.enlarge ha) κ C := ⟨mesh.shape,ref,hi⟩

end CNSAV.FEM
