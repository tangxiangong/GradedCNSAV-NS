import CNSAV.PatchVelocity

/-! Cellwise work identity and mass bound for a single two-element Taylor–Hood test. -/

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
variable (a : Interface mesh i) (G : Fin n → Plane) (j : Fin n)

/-- One element contributes its gradient times the moment of the
scalar shape, in the direction of the full two-cell reading. -/
theorem work_piece :
    (∫ z in interior (mesh.elem j).cell, ⟪G j,a.term G j z⟫)=
      ⟪moment (mesh.elem j) a.start a.stop • G j,a.reading G⟫ := by
  simp only [term,piece,moment,real_inner_smul_left,real_inner_smul_right,integral_mul_const]

/-- The finite quadratic field is square integrable on a cell. -/
theorem term_sq :
    IntegrableOn (fun z => ‖a.term G j z‖^2) (interior (mesh.elem j).cell) :=
  integrable_cell _ ((a.poly G j).smooth.continuous.norm.pow 2)

/-- The scalar edge bubble is bounded by one everywhere on the cell.
The same bound holds on nonincident triangles by vanishing there. -/
theorem term_le (hz : z ∈ (mesh.elem j).cell) : ‖a.term G j z‖ ≤ ‖a.reading G‖ := by
  by_cases hn : a.piece j z=0
  · simp [term,hn]
  have he := (shape_range (active_ends hn a.first.1) hz).2
  rw [term,piece,norm_smul,Real.norm_of_nonneg he.1]
  exact mul_le_of_le_one_left (norm_nonneg _) he.2

/-- The cell area gives the local squared mass bound. -/
theorem mass_piece :
    (∫ z in interior (mesh.elem j).cell, ‖a.term G j z‖^2) ≤
      AffinePressure.disk*h^2*‖a.reading G‖^2 := by
  have hfin := ((measure_mono interior_subset).trans_lt
    ((mesh.elem j).compact.measure_lt_top (μ := volume))).ne
  have he := setIntegral_mono_on (a.term_sq G j)
    (integrableOn_const (C := ‖a.reading G‖^2) hfin) isOpen_interior.measurableSet
    (fun _ hz => pow_le_pow_left₀ (norm_nonneg _) (a.term_le G j (interior_subset hz)) 2)
  rw [setIntegral_const,smul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right
    (area_upper (mesh.diameter j) (mesh.shape j).pos) (sq_nonneg _))

end Interface

end Mixed

end CNSAV.Domain
