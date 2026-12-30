import CNSAV.TilePartners

/-! Transport of physical integrals to a single reference triangle with a finite sum over oriented cells. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}
open Domain.Mixed FEM.Fan
variable {g : Tile m → Plane} {Y : Plane → ℝ} {q : Scalar box} {w : Velocity box}

variable {P Q : Tile m → Plane → ℝ}

/-- Physical integral of reference-cell densities with the exact
Jacobian weights of this tiling. -/
noncomputable def total (P : Tile m → Plane → ℝ) :=
  ∑ u, u.triangle.jac*(∫ y in interior reference, P u y)

/-- Rewrite a mass integral using its physical representative on
each cell. The mesh skeleton is removed only through an a.e. identity. -/
theorem total_eq (hm : 0 < m) (hi : IntegrableOn φ box.region)
    (he : ∀ u, φ =ᵐ[volume.restrict (interior u.triangle.cell)] P u) :
    (∫ x in box.region, φ x)=total (fun u y => P u (u.triangle.map y)) := by
  rw [setIntegral_congr_set (open_cells (mesh hm)).symm,
    integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet) (mesh hm).disjoint
      (fun i => hi.mono_set ((mesh hm).inside i))]
  unfold total
  refine Fintype.sum_equiv (enumerate m) _ _ (fun i => ?_)
  change (∫ x in interior (enumerate m i).triangle.cell, φ x)=_
  rw [integral_congr_ae (he _),Triangle.cell_integral,smul_eq_mul]

/-- The orientation changes the sign of the scale but does not change
the absolute Jacobian. -/
theorem partner_jac (u : Tile m) : u.partner.triangle.jac=u.triangle.jac := by
  simp only [triangle,slant_jac,← sq_abs u.partner.step,← sq_abs u.step,abs_step]

/-- Reindexing the weighted integrals by the partner permutation. -/
theorem total_partner (P : Tile m → Plane → ℝ) :
    total (fun u => P u.partner)=total P := by
  unfold total
  refine Fintype.sum_equiv (Equiv.ofBijective partner involution.bijective) _ _ (fun u => ?_)
  change _=u.partner.triangle.jac*(∫ y in interior reference, P u.partner y)
  rw [partner_jac]

/-- A constant factor passes through both the reference integral
and the finite sum. -/
theorem total_mul (a : ℝ) (P : Tile m → Plane → ℝ) :
    total (fun u y => a*P u y)=a*total P := by
  simp only [total,integral_const_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- A common positive constant is the integral of the reference
profile relative to reference area. -/
theorem total_profile (f : Tile m → ℝ) :
    total (fun u y => profile y*f u)=meanBubble*total (fun u _ => f u) := by
  have hp : volume.real (interior reference) ≠ 0 := by
    intro hv
    have h := meanBubble_pos
    simp [meanBubble,hv] at h
  simp only [total,integral_mul_const,setIntegral_const,smul_eq_mul,Finset.mul_sum,meanBubble]
  refine Finset.sum_congr rfl fun u _ => ?_
  field_simp

end Tile

end CNSAV.Experiment
