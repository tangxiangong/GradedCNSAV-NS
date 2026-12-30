import CNSAV.CellDifferential
import CNSAV.JumpBounds
import CNSAV.BrokenTransfer

/-! The original broken Hʳ inequality with its two powers of the maximum diameter and the physical cell integrals. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {E : Type*} [NormedAddCommGroup E] {v : Mass Ω E} {u : Fin n → Plane → E}
variable [NormedSpace ℝ E] {g : Mass Ω (Plane →L[ℝ] E)} {r : ℝ}

/-- The intrinsic fractional sum norm of any mass field is
controlled by its mass and the full zero-extended seminorm. -/
theorem mass_criterion (Ω : Polygon) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (ha : 2 ≤ A) :
    Criterion ⊤ Norm.norm (rep (Ω := Ω)) (fractionalClass E (area Ω) r) r A := by
  intro v _ hv
  obtain ⟨hm,he⟩ := fractional_restrict (u := v) hv
  refine ⟨hm,?_⟩
  let a := ‖v‖
  let b := ‖(jump_graph E (area Ω) r).map v‖
  change (a+b)^2 ≤ A*(a^2+seminormSq r (rep v))
  have h₁ := add_nonneg (sq_nonneg a) ((sq_nonneg b).trans he)
  apply le_trans _ (mul_le_mul_of_nonneg_right ha h₁)
  change b^2 ≤ _ at he
  linarith only [sq_nonneg (a-b),he]

/-- The two cell sums use the same h and allow entirely unrelated
traces on the two sides of an interior edge. -/
noncomputable def cellWeights (mesh : Triangulation Ω n h A) (r : ℝ)
    (v : Mass Ω E) (g : Mass Ω (Plane →L[ℝ] E)) : ℝ :=
  ∑ i, (h^(-2*r)*(∫ x in interior (mesh.elem i).cell, ‖rep v x‖^2)+
    h^(2-2*r)*(∫ x in interior (mesh.elem i).cell, ‖rep g x‖^2))

/-- Sum the separate mass and derivative integrals over all
physical interiors, without a factor depending on the cell count. -/
theorem cell_weights (mesh : Triangulation Ω n h A) (r : ℝ)
    (v : Mass Ω E) (g : Mass Ω (Plane →L[ℝ] E)) :
    cellWeights mesh r v g=(h^(-r))^2*(‖v‖^2+(h*‖g‖)^2) := by
  have h₁ := cell_masses (u := fun _ => rep v) (v := v) (mesh := mesh)
    (fun _ => EventuallyEq.rfl)
  have h₂ := cell_masses (u := fun _ => rep g) (v := g) (mesh := mesh)
    (fun _ => EventuallyEq.rfl)
  have hu : h^(-2*r)=(h^(-r))^2 := by
    rw [← Real.rpow_mul_natCast mesh.pos.le]; push_cast; congr 1; ring
  have hd : h^(2-2*r)=h^(-2*r)*h^2 := by
    rw [← Real.rpow_two,← Real.rpow_add mesh.pos]; congr 1; ring
  rw [cellWeights,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h₁,h₂,hd,hu]
  ring

end CNSAV.Domain
