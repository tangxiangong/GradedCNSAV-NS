import CNSAV.ConvexMean

/-! Normalized Helmholtz decomposition and uniqueness from the Neumann tests alone. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}

/-- The normalized potential of each mass field is unique already
by the Neumann identity. The Helmholtz projection removes its gradient. -/
theorem helmholtz_potential (x : Velocity Ω) :
    ∃ p ∈ (pressure Ω).space, x=helm Ω x+gradQ Ω p ∧ helm Ω (gradQ Ω p)=0 ∧
      ∀ q ∈ (pressure Ω).space, (∀ z ∈ scalarFirst Ω false,
        ⟪gradQ Ω q,gradQ Ω z⟫=⟪x,gradQ Ω z⟫) ↔ q=p := by
  obtain ⟨p,hp,he,ht⟩ := (potential Ω).decompose (trace_density Ω) x
  refine ⟨p,hp,he,helm_gradient hp.1,?_⟩
  intro q hq
  constructor
  · intro h
    exact (mean_poincare (Ω := Ω) le_rfl).unique hq hp
      fun z hz => (h z hz).trans (ht z hz).symm
  · rintro rfl
    exact ht

end CNSAV.Domain
