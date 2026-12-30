import CNSAV.DirichletGraph

/-! The continuous solenoidal test space as a closed subspace of the gradient mass space, with its exact homogeneous Dirichlet norm. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
namespace Energy

/-- The continuous no-slip solenoidal space, before changing the norm. -/
noncomputable def kernel (Ω : Polygon) := dir Ω ⊓ free Ω

/-- The space V of weak tests, represented isometrically by its gradients. -/
noncomputable def space (Ω : Polygon) := Stationary.gradients (kernel Ω) (grad Ω)

private theorem reconstruction (Ω : Polygon) :
    ∃ J : space Ω →L[ℝ] Velocity Ω, (∀ v, J v ∈ kernel Ω ∧ grad Ω (J v)=v) ∧
      ∀ u ∈ kernel Ω, ∃ v, J v=u :=
  Stationary.inverse (C := 1+diam Ω.region) (fun _ h => velocity_poincare Ω _ h.1)

/-- Continuous embedding of V into the original velocity mass space. -/
noncomputable def mass (Ω : Polygon) := Classical.choose (reconstruction Ω)

/-- Each weak test belongs to both the zero-trace and solenoidal spaces. -/
theorem member (a : space Ω) : mass Ω a ∈ kernel Ω :=
  ((Classical.choose_spec (reconstruction Ω)).1 a).1

/-- The weak gradient of the embedded test is its ambient tensor. -/
theorem gradient (a : space Ω) : grad Ω (mass Ω a)=a :=
  ((Classical.choose_spec (reconstruction Ω)).1 a).2

/-- Every admissible velocity is the image of a weak test. -/
theorem represent (hu : u ∈ kernel Ω) : ∃ a : space Ω, mass Ω a=u :=
  (Classical.choose_spec (reconstruction Ω)).2 _ hu

/-- The zero-trace gradient graph is closed. Intersecting its mass
coordinate with the closed solenoidal subspace preserves this property. -/
theorem closed (Ω : Polygon) : IsClosed (space Ω : Set (MatrixField Ω)) := by
  apply Stationary.closed (J := mass Ω) (fun v => ⟨member v,gradient v⟩)
  intro v x g hv hx hg
  have h := Stationary.vector_closed v x g (fun n => (hv n).1) hx hg
  exact ⟨⟨h.1,(gradients Ω).isClosed_orthogonal.mem_of_tendsto hx
    (Eventually.of_forall fun n => (hv n).2)⟩,h.2⟩

/-- Completeness in the exact test norm follows from closedness. -/
instance (Ω : Polygon) : CompleteSpace (space Ω) := (closed Ω).completeSpace_coe

end Energy

end CNSAV.Domain
