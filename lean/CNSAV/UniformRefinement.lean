import CNSAV.MixedStability
import CNSAV.RedSequence
import CNSAV.FamilyPreparation

/-! A certified refining mixed family for both velocity spaces, without a mesh-existence assumption. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}

/-- On the given polygon the same sequence of actual triangulations
supports both methods with one shape bound and one positive mixed constant. -/
theorem mixed_refinement (Ω : Polygon) :
    ∃ κ β : ℝ, 1 ≤ κ ∧ 0 < β ∧ ∃ p : ∀ e, MeshFamily Ω κ β e,
      (p .mini).count = (p .taylorHood).count ∧
      (p .mini).size = (p .taylorHood).size ∧
      ∀ i, HEq ((p .mini).mesh i) ((p .taylorHood).mesh i) := by
  obtain ⟨A,ha,N,h,m,ht,hv⟩ := Red.refining Ω
  obtain ⟨β,hb,hs⟩ := Mixed.uniform Ω ha
  exact ⟨A,β,ha,hb,fun e => ⟨N,h,m,fun i => hs e _ _ (m i) (fun _ => hv i),ht⟩,
    rfl,rfl,fun _ => HEq.rfl⟩

end CNSAV.Domain
