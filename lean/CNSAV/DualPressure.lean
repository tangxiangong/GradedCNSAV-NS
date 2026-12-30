import CNSAV.StreamRange
import CNSAV.ProjectionPoisson
import CNSAV.StreamTrace
import CNSAV.InteriorDensity

/-! Dirichlet gradient representatives of the two pressure derivatives, obtained by the proved solenoidal projection and stream theorem. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {w z₀ : Scalar Ω} {i j : Fin 2} {ψ : Plane → ℝ}
    {R M D L K t₀ b d r : ℝ} {X Y : Whole ℝ} {S : Set Plane}
namespace Conjugacy

/-- Coordinate derivatives of a scalar in the physical weak graph. -/
noncomputable def part (i : Fin 2) (q : Scalar Ω) := coord Ω i (gradQ Ω q)

/-- The Cauchy–Riemann identities against every zero-trace scalar test. -/
structure Pair (p q : Scalar Ω) : Prop where
  /-- The first derivative of the real field equals the second of the conjugate. -/
  first : ∀ z ∈ scalarFirst Ω true, ⟪p,part 0 z⟫=⟪q,part 1 z⟫
  /-- The second derivative of the real field is minus the first of the conjugate. -/
  second : ∀ z ∈ scalarFirst Ω true, ⟪p,part 1 z⟫= -⟪q,part 0 z⟫

/-- The quantitative estimate needed for a pair with normalized first field. -/
def Estimate (Ω : Polygon) (C : ℝ) :=
  ∀ p q : Scalar Ω, Pair p q → p ∈ meanZero Ω → ‖p‖ ≤ C*‖q‖

/-- The variational equation for an individual row of the continuous velocity. -/
def Row (q : Scalar Ω) (i : Fin 2) (p : Scalar Ω) :=
  p ∈ scalarFirst Ω true ∧ ∀ z ∈ scalarFirst Ω true,
    ⟪gradQ Ω p,gradQ Ω z⟫=⟪q,part i z⟫

/-- Applying the scalar stream result to a projected quarter turn solves
the Dirichlet row equation with no elliptic regularity input. -/
theorem solve (q : Scalar Ω) (i : Fin 2) : ∃ p, Row q i p := by
  let v := rotation Ω (insertField Ω i q)
  obtain ⟨p,⟨hp,he⟩,_⟩ := stream_exists (helm_mem v)
  refine ⟨p,hp,?_⟩
  intro z hz
  rw [← rotation_inner,he,helm_symmetric,helm_fixed.mpr (rotated_free (trace_density Ω) hz)]
  unfold v
  rw [rotation_inner,component_pair]
  fin_cases i <;> simp [coord_insert,part]

/-- The two off-diagonal products agree after integration because
the first scalar has homogeneous trace. -/
theorem exchange (hp : p ∈ scalarFirst Ω true) (hz : z₀ ∈ scalarFirst Ω true) :
    ⟪part 0 p,part 1 z₀⟫=⟪part 1 p,part 0 z₀⟫ := by
  have ht : z₀ ∈ scalarFirst Ω false := ⟨_,fun j => (scalar_trace hz j).interior⟩
  have h := free_iff.mp (rotated_free (trace_density Ω) hp) z₀ ht
  rw [component_pair,Fin.sum_univ_two,rotation_zero,rotation_one,inner_neg_left,
    neg_add_eq_zero] at h
  exact h.symm

/-- The pressure remaining after subtraction of the divergence of the two
rows is conjugate to their signed curl. -/
theorem conjugate (hp : Row q 0 p) (hw : Row q 1 w) :
    Pair (q-(part 0 p+part 1 w)) (part 1 p-part 0 w) := by
  constructor <;> intro z hz
  · have h := hp.2 z hz
    rw [component_pair,Fin.sum_univ_two] at h
    rw [inner_sub_left,inner_add_left,inner_sub_left,← h,exchange hw.1 hz]
    unfold part
    ring
  · have h := hw.2 z hz
    rw [component_pair,Fin.sum_univ_two] at h
    rw [inner_sub_left,inner_add_left,inner_sub_left,← h,exchange hp.1 hz]
    unfold part
    ring

end Conjugacy

end CNSAV.Domain
