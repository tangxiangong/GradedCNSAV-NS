import CNSAV.EnergySpace
import CNSAV.DualPath
import CNSAV.StrongStokes
import CNSAV.ConvexMean

/-! Continuous Stokes operator on the solenoidal energy space and identification of its full mass graph. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
namespace Energy

/-- The negative Riesz map from the no-slip test space to its dual. -/
noncomputable def variational (Ω : Polygon) : space Ω →L[ℝ] (space Ω →L[ℝ] ℝ) :=
  -(InnerProductSpace.toDual ℝ (space Ω)).toContinuousLinearEquiv.toContinuousLinearMap

/-- The extension on arbitrary energy tests is the negative
gradient pairing in the original matrix mass space. -/
theorem weak_test (v w : space Ω) :
    variational Ω v w= -⟪grad Ω (mass Ω v),grad Ω (mass Ω w)⟫ := by
  rw [gradient,gradient]
  rfl

/-- On the physical graph, the extension agrees with the
projected Laplacian embedded by the mass pairing. -/
theorem extension {v : space Ω} (hv : mass Ω v ∈ stokesDomain Ω) :
    pivot (mass Ω) (stokes Ω (mass Ω v))=variational Ω v := by
  apply ContinuousLinearMap.ext
  intro w
  rw [pivot_apply,stokes_test (trace_density Ω) hv (member w).1 (member w).2,weak_test]

/-- A solenoidal mass representative of the dual value exists
exactly on the strong graph, and then is its Stokes image. -/
theorem domain_iff (h : StokesRegularity Ω C) (v : space Ω) (hx : x ∈ free Ω) :
    pivot (mass Ω) x=variational Ω v ↔
      mass Ω v ∈ stokesDomain Ω ∧ stokes Ω (mass Ω v)=x := by
  constructor
  · intro he
    apply (h.adjoint (trace_density Ω) (member v).2 hx).mp
    intro z hz
    obtain ⟨w,rfl⟩ := represent (u := z) ⟨hz.1.1,hz.2⟩
    rw [real_inner_comm,stokes_test (trace_density Ω) hz (member v).1 (member v).2,
      real_inner_comm,← weak_test,← he,pivot_apply]
  · rintro ⟨hv,rfl⟩
    exact extension hv


end Energy

end CNSAV.Domain
