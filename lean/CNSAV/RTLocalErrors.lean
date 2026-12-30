import CNSAV.RTColumnMass

/-! Cellwise estimates for the L² representatives of the physical canonical interpolant. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e : Fin 3 → ℝ × ℝ} {L : Plane →L[ℝ] Plane}
variable {F : Whole Plane} {G : Whole (Plane →L[ℝ] Plane)} {B : Radii simplex}
    {P Q : Plane → Plane →L[ℝ] Plane}
variable {p : Plane → Tensor} {H : Plane → Plane →L[ℝ] Tensor}
    {u : Velocity Ω} {l : Fin n}
variable {b : Velocity Ω}

/-- A continuous representative on the physical cell and the transported
RT polynomial give the actual integral in the error definition. -/
theorem cell_error (mesh : Triangulation Ω n h A) (l : Fin n) (hf : f =ᵐ[area Ω] u)
    (hb : rep b =ᵐ[volume.restrict (interior (mesh.elem l).cell)] interpolant (mesh.elem l) f) :
    cellSquare mesh (u-b) l=∫ x in interior (mesh.elem l).cell,
      ‖f x-interpolant (mesh.elem l) f x‖^2 := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (rep_sub u b),hb,
    ae_restrict_of_ae_restrict_of_subset (mesh.inside l) ((rep_ae u).trans hf.symm)]
    with x he hv hu
  simp only [he,Pi.sub_apply,hu,hv]

/-- One common threshold on the shape constant gives the two cell estimates
for every no-slip strong datum and every mesh. -/
theorem local_errors (Ω : Polygon) (κ : ℝ) :
    ∃ A : ℝ, κ ≤ A ∧ ∀ {n h} (mesh : Triangulation Ω n h A) (l : Fin n),
      (mesh.elem l).Shape h κ → ∀ (u b : Velocity Ω) (f : Plane → Plane), u ∈ strong Ω →
      Continuous f → f =ᵐ[area Ω] u →
      rep b =ᵐ[volume.restrict (interior (mesh.elem l).cell)] interpolant (mesh.elem l) f →
      cellSquare mesh (u-b) l ≤ (A*h)^2*cellSquare mesh (grad Ω u) l ∧
      cellSquare mesh (u-b) l ≤ (A*h^2)^2*
        (cellSquare mesh (grad Ω (derivative Ω 0 u)) l+
         cellSquare mesh (grad Ω (derivative Ω 1 u)) l) := by
  obtain ⟨C,hC,h₁⟩ := matrix_first κ
  obtain ⟨D,hD,h₂⟩ := matrix_second κ
  let A := max κ (max (Real.sqrt C) (Real.sqrt (2*D)))
  have ha : κ ≤ A := le_max_left _ _
  have hc : C ≤ A^2 := (Real.sqrt_le_iff.mp
    ((le_max_left _ _).trans (le_max_right _ _) : Real.sqrt C ≤ A)).2
  have hd : 2*D ≤ A^2 := (Real.sqrt_le_iff.mp
    ((le_max_right _ _).trans (le_max_right _ _) : Real.sqrt (2*D) ≤ A)).2
  refine ⟨A,ha,?_⟩
  intro n h mesh l ht u b f hu hf he hb
  let G := grad Ω u
  let H := differential mesh G
  have hw : WeakDerivative (interior (mesh.elem l).cell) f (fun x => action.flip (rep G x)) :=
    ((gradient_weak (dir_first _ hu.1)).restrict (mesh.inside l)).congr
      (ae_restrict_of_ae_restrict_of_subset (mesh.inside l) ((rep_ae u).trans he.symm)) .rfl
  have hh : CellDerivative mesh G H := by
    unfold H G
    rw [(strong_cells mesh hu).value]
    exact strong_cells mesh hu
  rw [cell_error mesh l he hb]
  constructor
  · refine (h₁ ht hf (rep_measurable G) ((rep_mem G).restrict _) hw).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      (integral_nonneg fun _ => sq_nonneg _)
  · refine (h₂ ht hf (rep_measurable G) ((rep_mem G).restrict _) hw
      (rep_measurable H) ((rep_mem H).restrict _) (hh l)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hessian_mass mesh hu l)
      (by positivity : 0 ≤ D*(h^2)^2)).trans ?_
    rw [← mul_assoc,show D*(h^2)^2*2=(2*D)*(h^2)^2 by ring,mul_pow A]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
      (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))

end Raviart

end CNSAV.Domain
