import CNSAV.ReferenceElement

/-! The broken fractional seminorm estimate. Each local estimate uses
only the reference extension theorem, change of variables and shape
regularity. The assembly constant does not contain the number of cells. -/

namespace CNSAV.FEM
open Set MeasureTheory
open scoped BigOperators

variable {Y : Type*} [NormedAddCommGroup Y] {r h A : ℝ} {n : ℕ}
variable {T : Triangle} {u : Plane → Y}
variable [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {g : Plane → Plane →L[ℝ] Y}

/-- Constant in the estimate for a single element. -/
noncomputable def cellFactor (r A : ℝ) := A*A^(2+2*r)*A*(1+A^2)

/-- Positive element constant. -/
theorem cellFactor_pos (ha : 0 < A) (r : ℝ) : 0 < cellFactor r A := by
  unfold cellFactor
  positivity

private theorem scaling (s : T.Shape h A) (r : ℝ) :
    T.jac*(A/h)^(2+2*r) ≤ A*A^(2+2*r)*h^(-2*r) := by
  have ht := s.pos
  have ha := s.one
  apply (mul_le_mul_of_nonneg_right s.area (by positivity : 0 ≤ (A/h)^(2+2*r))).trans_eq
  have he : h^2/h^(2+2*r)=h^(-2*r) := by
    rw [← Real.rpow_two,← Real.rpow_sub ht,show 2-(2+2*r)= -2*r by ring]
  rw [Real.div_rpow (by positivity) ht.le,← he]
  ring

/-- Fractional seminorm of a single physical zero extension with the
mass and first-derivative terms at their respective scales. -/
theorem Piece.bound (b : Piece T u g) (s : T.Shape h A)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) (ref : ReferenceExtension Y r A) :
    Integrable (differences r u) ∧
    seminormSq r u ≤ cellFactor r A*h^(-2*r)*(massSq u+h^2*massSq g) := by
  have ha := zero_lt_one.trans_le s.one
  have ht := s.pos
  have hj := T.jac_pos
  obtain ⟨hi,he⟩ := ref hr _ _ b.pulled
  obtain ⟨hg,hh⟩ := s.pull hr.1 b.physical.measurable hi
  have h₁ : T.jac*seminormSq r (u ∘ T.map) ≤ A*(1+A^2)*(massSq u+h^2*massSq g) := by
    have h₂ := mul_le_mul_of_nonneg_left he hj.le
    rw [T.mass u]
    linarith only [h₂,mul_le_mul_of_nonneg_left (b.derivative s) ha.le,
      mul_nonneg (show 0 ≤ A^3*T.jac by positivity) (massSq_nonneg (u ∘ T.map)),
      mul_nonneg (show 0 ≤ A*h^2 by positivity) (massSq_nonneg g)]
  have h₃ : 0 ≤ T.jac*seminormSq r (u ∘ T.map) :=
    mul_nonneg hj.le (integral_nonneg (fun x => by unfold differences; positivity))
  have hm := mul_le_mul (scaling s r) h₁ h₃ (by positivity)
  unfold cellFactor
  refine ⟨hg,hh.trans ?_⟩
  linarith only [hm]

variable {Ω : Polygon} {mesh : Triangulation Ω n h A}

/-- A broken H¹ field represented by its physical cell extensions. -/
structure Pieces (mesh : Triangulation Ω n h A) (Y : Type*) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [MeasurableSpace Y] where
  /-- The functions vanish outside the respective open triangles. -/
  value : Fin n → Plane → Y
  /-- Similarly extended element derivatives. -/
  gradient : Fin n → Plane → Plane →L[ℝ] Y
  /-- Weak differentiation is imposed separately in each element. -/
  localH1 : ∀ i, Piece (mesh.elem i) (value i) (gradient i)

namespace Pieces
variable (b : Pieces mesh Y)

/-- Total mass squared, as a sum over the disjoint interiors. -/
noncomputable def mass := ∑ i, massSq (b.value i)

/-- Total broken first derivative squared. -/
noncomputable def energy := ∑ i, massSq (b.gradient i)

omit [BorelSpace Y] [SecondCountableTopology Y] in
/-- Separation follows from the actual mesh partition. -/
theorem separate : Separate b.value := by
  intro x i j hi hj
  by_contra h
  have hx : x ∈ interior (mesh.elem i).cell :=
    Classical.byContradiction fun hh => hi ((b.localH1 i).physical.field x hh)
  have hy : x ∈ interior (mesh.elem j).cell :=
    Classical.byContradiction fun hh => hj ((b.localH1 j).physical.field x hh)
  exact Set.disjoint_left.mp (mesh.disjoint h) hx hy

/-- The assembled two-point estimate on the entire plane. -/
theorem broken (hr : r ∈ Ioo (0:ℝ) (1/2)) (ref : ReferenceExtension Y r A) :
    Integrable (differences r (assemble b.value)) ∧
    seminormSq r (assemble b.value) ≤ 2*cellFactor r A*h^(-2*r)*(b.mass+h^2*b.energy) := by
  have h (i) := (b.localH1 i).bound (mesh.shape i) hr ref
  obtain ⟨hi,he⟩ := b.separate.integral (fun i => (b.localH1 i).physical.measurable)
    (fun i => (h i).1)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  refine ⟨hi,(he.trans (mul_le_mul_of_nonneg_left hh (by norm_num))).trans_eq ?_⟩
  unfold mass energy
  ring

end Pieces

end CNSAV.FEM
