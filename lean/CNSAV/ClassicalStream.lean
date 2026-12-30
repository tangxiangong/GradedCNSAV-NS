import CNSAV.ClassicalFlux

/-! The conforming pointwise stream space and the common scalar stiffness solve for the advecting fields. -/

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

open Domain.Raviart
variable {Y : Fin n → Plane → Plane} {P : Fin n → Plane → ℝ}
    {o o' : Fin n × Fin 3} {l₁ : Fin 3}

/-- A globally continuous, zero-extended scalar which is quadratic
on each closed physical cell. -/
def StreamForm (mesh : Triangulation Ω n h A) (q : Scalar Ω) :=
  ∃ φ : Plane → ℝ, Continuous φ ∧ (∀ x ∉ Ω.region, φ x=0) ∧ φ =ᵐ[area Ω] q ∧
    ∀ i, ∃ ψ, FEM.Polynomial 2 ψ ∧ EqOn φ ψ (mesh.elem i).cell

/-- No additional smoothness of the stream is encoded by its weak
gradient realization. -/
theorem stream_iff : QuadraticStream mesh q ↔ StreamForm mesh q := by
  constructor
  · intro hq
    obtain ⟨φ,P,hφ,hz,h⟩ := stream_values hq
    refine ⟨φ,hφ,hz,?_,fun i => ⟨P i,(h i).1,(h i).2.1⟩⟩
    apply cells_ae mesh
    intro i
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,(h i).2.2,
      cell_rep mesh q i] with x hx h₁ h₂
    exact ((h i).2.1 (interior_subset hx)).trans (h₁.symm.trans h₂)
  · rintro ⟨φ,_,hz,he,h⟩
    choose P hs hp using h
    have hr (i) : rep q =ᵐ[volume.restrict (interior (mesh.elem i).cell)] P i := by
      filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
        cell_rep mesh q i,ae_restrict_of_ae_restrict_of_subset (mesh.inside i) he] with x hx hu hv
      exact (hu.trans hv.symm).trans (hp i (interior_subset hx))
    exact ⟨glued_first (fun i => (hs i).smooth) hp (fun _ => hz) hr,
      fun i => ⟨_,hs i,hr i⟩⟩

/-- The entire solenoidal RT₁ space equals the rotated gradients of
the continuous, no-slip scalar quadratics. The scalar is unique. -/
theorem stream_range : FluxForm mesh v ↔
    ∃! q, StreamForm mesh q ∧ rotation Ω (gradQ Ω q)=v := by
  simp only [← flux_iff,← stream_iff,rt_stream_iff]

/-- The same bilinear form yields every advector by a unique scalar
Poisson solve, without restricting its mass input to a kernel. -/
theorem stream_projection (l : Level Ω A e) (u : Velocity Ω) :
    ∃ q, (StreamForm l.triangulation q ∧
        ∀ z, StreamForm l.triangulation z → ⟪gradQ Ω q,gradQ Ω z⟫=⟪u,rotation Ω (gradQ Ω z)⟫) ∧
      rotation Ω (gradQ Ω q)=l.flux u ∧
      ∀ y, StreamForm l.triangulation y →
        (∀ z, StreamForm l.triangulation z → ⟪gradQ Ω y,gradQ Ω z⟫=⟪u,rotation Ω (gradQ Ω z)⟫) →
        y=q := by
  simp only [← stream_iff]
  exact projection_poisson l.rt u

end Conforming

end CNSAV.Domain
