import CNSAV.MomentPairing
import CNSAV.PatchSums

/-! The two incident cells produce a perfect square. The local mass estimate for their joint test uses at most twice the disk area. -/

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

namespace Interface
variable (a : Interface mesh i) (G : Fin n → Plane)

/-- Summed work is exactly the square of the two-cell reading.
The two incident elements can have different areas. -/
theorem exact_work :
    (∑ j, ∫ z in interior (mesh.elem j).cell, ⟪G j,a.term G j z⟫)=‖a.reading G‖^2 := by
  rw [a.incident_sum]
  · rw [a.work_piece,a.work_piece,← inner_add_left]
    exact real_inner_self_eq_norm_sq (a.reading G)
  intro j hl hr
  simp only [term,a.off hl hr,zero_smul,inner_zero_right,integral_zero]

/-- The two-cell test costs at most twice the disk-area upper bound
times its work. -/
theorem pair_mass :
    (∑ j, ∫ z in interior (mesh.elem j).cell, ‖a.term G j z‖^2) ≤
      2*AffinePressure.disk*h^2*‖a.reading G‖^2 := by
  rw [a.incident_sum]
  · exact (add_le_add (a.mass_piece G a.left) (a.mass_piece G a.right)).trans_eq (by ring)
  intro j hl hr
  simp [term,a.off hl hr]

end Interface

end Mixed

end CNSAV.Domain
