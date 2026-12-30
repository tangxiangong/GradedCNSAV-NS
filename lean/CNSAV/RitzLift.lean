import CNSAV.MixedEndpoints
import CNSAV.RitzEquations

/-! Mixed recovery from a full discrete force in the ambient mass space. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {z w u : Velocity Ω} {π q : Scalar Ω} {y : l.space.mass}
open Scale

set_option maxHeartbeats 500000 in
/-- The continuous lift has full mixed forcing in L². Both
the exact strong pressure balance and the Ritz equation recover
the same discrete velocity, with no condition on the continuous
divergence of the discrete load. -/
theorem Level.Analysis.ritz_lift (m : l.Analysis K r) (v : l.space.mass) :
    let f : Velocity Ω := stokesOperator l.space.identify v
    K f ∈ strong Ω ∧ K f ∈ free Ω ∧ ∃ π ∈ (Domain.pressure Ω).space,
      -laplace Ω (K f)+gradQ Ω π=f ∧
      strongNorm (K f)+(‖π‖+‖gradQ Ω π‖) ≤ A*‖stokesOperator l.space.identify v‖ ∧
      ∃! q, l.RitzPair (K f) π v q := by
  intro f
  let a := m.mesh.elliptic
  have hz : K f ∈ strong Ω := a.domain f
  have hf : K f ∈ free Ω := helm_fixed.mp (a.inverse.range f)
  obtain ⟨π,hp,he,hr⟩ := a.regular f
  refine ⟨hz,hf,π,hp,?_,?_,?_⟩
  · apply sub_eq_zero.mp
    apply dir_separate
    intro u hu
    have h : ⟪grad Ω (K f),grad Ω u⟫=⟪f,u⟫+⟪π,divergence Ω u⟫ := he _ hu
    rw [inner_sub_left,inner_add_left,pressure_parts (trace_density Ω) hp.1 hu,
      ← laplace_parts (trace_density Ω) hz hu,h]
    ring
  · exact hr
  have hs : FEM.Ritz l.space.pair (K f) π v := by
    have h := l.space.pair.ritz_load hz.1 (helm_fixed.mpr hf) (f := f) (π := π) he
    have h₁ : project l.space.mass.subtypeₗᵢ f=stokesOperator l.space.identify v :=
      project_embed l.space.mass.subtypeₗᵢ (stokesOperator l.space.identify v)
    rw [solve_unique _ _ _ v h₁.symm] at h
    exact h
  obtain ⟨q,hq⟩ := hs.mixed
  refine ⟨q,(Level.ritz_iff hz.1 hf).mpr ⟨v,rfl,hq⟩,?_⟩
  intro q' hq'
  obtain ⟨w,_,hw⟩ := (Level.ritz_iff hz.1 hf).mp hq'
  exact (hw.unique m.mesh.mixed.stable hq).2

end CNSAV.Domain
