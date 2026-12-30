import CNSAV.SparsePatch
import CNSAV.PatchVelocity
import CNSAV.CellAssembly

/-! Summation of piecewise polynomial energy and work for the assembled quadratic test, using the overlap bound before integration. -/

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

/-- The assembled test costs at most sixteen times the sum of the
squared individual contributions. -/
theorem patch_point (G : Fin n → Plane) (j : Fin n) (z : Plane) :
    ‖patchTest J G j z‖^2 ≤ 16*∑ i, ‖(J i).term G j z‖^2 := by
  apply sparse_sq mesh j (fun i => (J i).term G j z)
  intro i hi
  have h : (J i).piece j z=0 := by
    by_contra hn
    exact hi ((J i).support hn)
  rw [Interface.term,h,zero_smul]

/-- Integrate the bounded-overlap inequality on one element. -/
theorem patch_integral (G : Fin n → Plane) (j : Fin n) :
    (∫ z in interior (mesh.elem j).cell, ‖patchTest J G j z‖^2) ≤
      16*∑ i, ∫ z in interior (mesh.elem j).cell, ‖(J i).term G j z‖^2 := by
  have hi := integrable_cell (mesh.elem j) ((patch_poly J G j).smooth.continuous.norm.pow 2)
  have hj (i : Fin n) (_ : i ∈ Finset.univ) :=
    integrable_cell (mesh.elem j) (((J i).poly G j).smooth.continuous.norm.pow 2)
  have he := integral_mono hi ((integrable_finset_sum _ hj).const_mul 16) (patch_point J G j)
  rwa [integral_const_mul,integral_finset_sum _ hj] at he

/-- Split the work on a triangle into the exact contributions of the
selected interfaces. -/
theorem patch_work (G : Fin n → Plane) (j : Fin n) :
    (∫ z in interior (mesh.elem j).cell, ⟪G j,patchTest J G j z⟫)=
      ∑ i, ∫ z in interior (mesh.elem j).cell, ⟪G j,(J i).term G j z⟫ := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      IntegrableOn (fun z => ⟪G j,(J i).term G j z⟫) (interior (mesh.elem j).cell) :=
    integrable_cell _ (continuous_const.inner ((J i).poly G j).smooth.continuous)
  simp only [patchTest,inner_sum]
  exact integral_finset_sum _ hi

end Mixed

end CNSAV.Domain
