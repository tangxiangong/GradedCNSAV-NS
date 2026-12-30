import CNSAV.PatchVelocity
import CNSAV.CellAssembly

/-! Summing the local two-direction or transferred bounds controls the actual pressure gradient in the polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}
open scoped Classical
variable {D : Set Plane} {I : Set (Fin n)} {i₁ i₂ i₃ : Fin n} {k₁ k₂ k₃ : Fin 3}
variable {G : Fin n → Plane} {p₁ p₂ : Plane} {R P : ℝ}
variable (J : ∀ i, Interface mesh i)

/-- Recover the mesh-scaled gradient on a single physical triangle.
The diameter is the maximum diameter of the given triangulation. -/
theorem recover_piece (a : Interface mesh i) (G : Fin n → Plane)
    (he : h^2*‖G i‖ ≤ recovery A*‖a.reading G‖) :
    h^2*(∫ _z in interior (mesh.elem i).cell, ‖G i‖^2) ≤
      AffinePressure.disk*(recovery A)^2*‖a.reading G‖^2 := by
  rw [setIntegral_const,smul_eq_mul]
  have h₁ := area_upper (mesh.diameter i) (mesh.shape i).pos
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁
    (sq_nonneg ‖G i‖)) (sq_nonneg h)).trans
  rw [show h^2*(AffinePressure.disk*h^2*‖G i‖^2)=
    AffinePressure.disk*(h^2*‖G i‖)^2 by ring,mul_assoc AffinePressure.disk]
  rw [← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he _) disk_positive.le

/-- Sum over the actual disjoint open cells, without introducing a
factor depending on the mesh cardinality. -/
theorem recover_gradient
    (hg : ∀ i, rep (gradQ Ω q) =ᵐ[volume.restrict (interior (mesh.elem i).cell)] (fun _ => G i))
    (he : ∀ i, h^2*‖G i‖ ≤ recovery A*‖(J i).reading G‖) :
    (h*‖gradQ Ω q‖)^2 ≤ AffinePressure.disk*(recovery A)^2*
      ∑ i, ‖(J i).reading G‖^2 := by
  have hm := cell_masses (mesh := mesh) (v := gradQ Ω q) (u := fun i _ => G i)
    (fun i => (hg i).symm)
  rw [mul_pow,← hm,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => recover_piece (J i) G (he i)

end Mixed

end CNSAV.Domain
