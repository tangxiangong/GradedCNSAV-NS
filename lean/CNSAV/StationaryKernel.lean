import CNSAV.ContinuousMultiplier
import CNSAV.DirichletGraph
import CNSAV.MixedStability
import CNSAV.EnergySpace

/-! Variational Stokes velocity and the continuous inf-sup estimate in the Hilbert spaces used for recovering the pressure. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
variable {p q : Scalar Ω} {G : MatrixField Ω}
namespace Stationary

/-- Mean-zero scalar mass space as a closed Hilbert space. -/
instance (Ω : Polygon) : CompleteSpace (meanZero Ω) :=
  (Submodule.span ℝ {constantOne Ω}).isClosed_orthogonal.completeSpace_coe

/-- The weak divergence on full Dirichlet tests. Its mean vanishes
by integration by parts with the constant pressure. -/
noncomputable def div (Ω : Polygon) : tests Ω →L[ℝ] meanZero Ω :=
  (((trace Ω).mkContinuous 2 trace_bound).comp (tests Ω).subtypeL).codRestrict (meanZero Ω) (by
    intro z
    obtain ⟨u,hu⟩ := z.prop
    change trace Ω z ∈ meanZero Ω
    rw [← hu]
    exact Conjugacy.normalized_div u.prop)

/-- The action in gradient coordinates agrees with physical divergence. -/
theorem div_apply (z : tests Ω) (h : grad Ω u=z) : (div Ω z : Scalar Ω)=divergence Ω u := by
  change trace Ω z=trace Ω (grad Ω u)
  rw [h]

/-- The geometric continuous divergence test applies to exactly these
spaces, where the norm of a test is its gradient mass. -/
theorem inf_sup (Ω : Polygon) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : meanZero Ω, ∃ v : tests Ω, ‖v‖ ≤ C*‖p‖ ∧
      ‖p‖^2 ≤ ⟪div Ω v,p⟫ := by
  obtain ⟨C,hc,h⟩ := Mixed.continuous_divergence Ω
  refine ⟨C,hc,?_⟩
  intro p
  obtain ⟨u,hu,hg,hp⟩ := h _ p.prop
  let z : tests Ω := ⟨grad Ω u,⟨⟨u,hu⟩,rfl⟩⟩
  exact ⟨z,hg,hp⟩

/-- Riesz representation in the no-slip solenoidal norm gives the
continuous variational velocity for every ambient mass load. -/
theorem velocity (Ω : Polygon) :
    ∃ K : Velocity Ω →L[ℝ] Velocity Ω, ∀ x, Stokes x (K x) ∧ ∀ u, Stokes x u → u=K x := by
  refine ⟨(Energy.mass Ω).comp (Energy.mass Ω).adjoint,?_⟩
  intro x
  let z := (Energy.mass Ω).adjoint x
  have h : Stokes x (Energy.mass Ω z) := by
    refine ⟨(Energy.member z).1,(Energy.member z).2,?_⟩
    intro v hv hf
    obtain ⟨w,rfl⟩ := Energy.represent ⟨hv,hf⟩
    rw [Energy.gradient,Energy.gradient]
    exact (Energy.mass Ω).adjoint_inner_left w x
  exact ⟨h,fun _ hy => hy.unique h (velocity_poincare Ω)⟩

end Stationary

end CNSAV.Domain
