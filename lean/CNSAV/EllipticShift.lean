import CNSAV.StationaryPressure
import CNSAV.GradientOperators
import CNSAV.ProjectedEquation
import CNSAV.BoundaryClosure

/-! The two qualitative convex-polygon regularity theorems and the resulting quantitative estimates for scalar and velocity operators. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
variable {p q : Scalar Ω} {G : MatrixField Ω}
namespace Stationary

/-- Grisvard, Elliptic Problems in Nonsmooth Domains, Chapter 3.
For the scalar Dirichlet problem on the convex plane polygon, a
weak solution with mass forcing has two interior weak derivatives.
The unknown and tests have zero trace in the compact closure sense. -/
def ScalarShift (Ω : Polygon) :=
  ∀ f p : Scalar Ω, ScalarNoSlip p →
    (∀ z, ScalarNoSlip z → ⟪gradQ Ω p,gradQ Ω z⟫=⟪f,z⟫) → p ∈ second Ω

/-- Kellogg and Osborn (1976), stationary Stokes regularity in a
convex polygon. Only H² membership of the weak velocity is used,
with zero boundary and divergence data and unit viscosity. The prescribed
pressure integral is zero and all compact-closure tests are allowed. -/
def VelocityShift (Ω : Polygon) :=
  ∀ (x u : Velocity Ω) (p : Scalar Ω), NoSlip u →
    (∫ z, p z ∂area Ω)=0 → divergence Ω u=0 →
    (∀ v, NoSlip v → ⟪grad Ω u,grad Ω v⟫=⟪x,v⟫+⟪p,divergence Ω v⟫) → u ∈ strong Ω

/-- The scalar solution operator, its first and its second weak
derivatives provide a single domain constant for all mass forces. -/
theorem ScalarShift.regularity (h : ScalarShift Ω) : ∃ A, DirichletPoisson Ω A := by
  obtain ⟨K,hk⟩ := poisson Ω
  have hr (x) := h x _ (scalar_no_slip_iff.mpr (hk x).1)
    (fun _ hv => (hk x).2.1 _ (scalar_no_slip_iff.mp hv))
  obtain ⟨D,hd⟩ := scalar_operator K (fun x => (hr x).1)
  obtain ⟨B,hb⟩ := vector_operator D (fun x => (hd x).symm ▸ (hr x).2)
  refine ⟨‖K‖+(‖D‖+‖B‖),fun x => ⟨K x,⟨hr x,(hk x).1⟩,(hk x).2.1,?_⟩⟩
  rw [secondNorm,firstNorm,← hd,← hb,add_mul,add_mul]
  exact add_le_add (K.le_opNorm _) (add_le_add (D.le_opNorm _) (B.le_opNorm _))

/-- On the vector graph the sum of the operator norms controls the
exact four-term strong norm used in the code. -/
theorem velocity_bound (K : Velocity Ω →L[ℝ] Velocity Ω) (h : ∀ x, K x ∈ strong Ω) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, strongNorm (K x) ≤ A*‖x‖ := by
  obtain ⟨D,hd⟩ := vector_operator K (fun x => dir_first _ (h x).1)
  obtain ⟨B,hb⟩ := second_operator K h 0
  obtain ⟨E,he⟩ := second_operator K h 1
  refine ⟨‖K‖+‖D‖+‖B‖+‖E‖,by positivity,fun x => ?_⟩
  rw [strongNorm,firstNorm,← hd,← hb,← he,add_mul,add_mul,add_mul]
  exact add_le_add (add_le_add (add_le_add (K.le_opNorm _) (D.le_opNorm _)) (B.le_opNorm _))
    (E.le_opNorm _)

end Stationary

end CNSAV.Domain
