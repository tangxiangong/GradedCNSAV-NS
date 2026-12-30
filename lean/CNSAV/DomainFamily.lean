import CNSAV.ContinuumExistence

/-! The failure theorem for the unpredicted start on a prescribed refining family. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}

/-- Failure of the unpredicted first step for either prescribed
element on a selection of meshes from an arbitrary admissible
refinement. No approximation or nonconvergence premise is needed. -/
theorem MeshFamily.failure (p : MeshFamily Ω κ β e) (lit : Literature Ω)
    (hκ : 1 ≤ κ) (hb : 0 < β) (ht : 0 < T)
    (lo : (3:ℝ)/4 < α) (hi : α < 1) :
    ∃ (x : Velocity Ω) (A : ℝ) (L : ℕ → Level Ω A e),
      x ∈ free Ω ∧ (∀ n, (L n).onMesh (p.mesh n)) ∧ Failure L x T α := by
  obtain ⟨x,Z,o⟩ := universal_obstruction Ω
  obtain ⟨B,C,M,A,K,a,b,ref,hs,sol⟩ := Literature.prepare lit.classical hκ hb quarter_order
  choose L onMesh _inf m using fun i =>
    a.level b quarter_order hb sol hs ref (p.mesh i) (p.stable i)
  have eq : (fun i => (L i).size)=p.size := funext fun i => (onMesh i).1
  have h : Refinement L := ⟨by rw [eq]; exact p.small,
    fun i => a.test_bounds b quarter_order (m i)⟩
  exact ⟨x,A,L,(o T ht).datum,onMesh,unpredicted_failure h (o T ht) lit.equation ht lo hi⟩

end CNSAV.Domain
