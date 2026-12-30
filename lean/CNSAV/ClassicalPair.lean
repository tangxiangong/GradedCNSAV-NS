import CNSAV.ClassicalFlux
import CNSAV.PressureTraces
import CNSAV.LevelForms

/-! Characterization of the mixed pair and its two orthogonal projections on the ambient mass space. -/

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
namespace Conforming
open Domain.Mixed
variable {l : Level Ω A e} {a₁ : Fin 2}

/-- The classical discrete kernel, with exactly the divergence tests of
the continuous piecewise affine pressure space. -/
def KernelForm (mesh : Triangulation Ω n h A) (e : Element) (v : Velocity Ω) :=
  VelocityForm mesh e v ∧ ∀ q, PressureForm mesh q → ⟪q,divergence Ω v⟫=0

/-- The full trial space consists precisely of the stated no-slip
continuous polynomials with the selected enrichment. -/
theorem velocity_space (l : Level Ω A e) (v : Velocity Ω) :
    v ∈ l.space.pair.vel ↔ VelocityForm l.triangulation e v :=
  (l.shapes.velocity v).trans velocity_iff

/-- The pressure space is exactly the classical continuous P₁ space
with zero mean. -/
theorem pressure_space (l : Level Ω A e) (q : Scalar Ω) :
    q ∈ l.space.pair.pres ↔ PressureForm l.triangulation q := by
  rw [l.shapes.pressure,← pressure_iff]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

/-- The velocity mass coordinates describe the entire discrete kernel. -/
theorem kernel_space (l : Level Ω A e) (v : Velocity Ω) :
    v ∈ l.space.mass ↔ KernelForm l.triangulation e v := by
  have hr : v ∈ l.space.mass ↔ ∃ w, l.space.mass.subtypeₗᵢ w=v := by
    exact ⟨fun h => ⟨⟨v,h⟩,rfl⟩,by rintro ⟨w,rfl⟩; exact w.property⟩
  rw [hr,l.space.pair.range,velocity_space,KernelForm]
  exact and_congr_right fun _ => forall_congr' fun q =>
    imp_congr (pressure_space l q) Iff.rfl

/-- Full L² projection onto the discrete pressure kernel for arbitrary
mass data, with a necessary and sufficient orthogonality test. -/
theorem physical_lift (l : Level Ω A e) (u : Velocity Ω) :
    l.lift u=v ↔ KernelForm l.triangulation e v ∧
      ∀ w, KernelForm l.triangulation e w → ⟪u-v,w⟫=0 := by
  have h : KernelForm l.triangulation e (l.lift u) := (kernel_space l _).mp (l.projectTo u).property
  have ht (w) (hw : KernelForm l.triangulation e w) : ⟪u-l.lift u,w⟫=0 := by
    have hy := l.pair u ⟨w,(kernel_space l _).mpr hw⟩
    rw [real_inner_comm,inner_sub_right]
    exact sub_eq_zero.mpr hy.symm
  constructor
  · rintro rfl
    exact ⟨h,ht⟩
  rintro ⟨hv,he⟩
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have ha : l.lift u-v=(u-v)-(u-l.lift u) := by abel
  nth_rw 1 [ha]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,he _ h,he _ hv,ht _ h,ht _ hv,sub_self]

end Conforming

end CNSAV.Domain
