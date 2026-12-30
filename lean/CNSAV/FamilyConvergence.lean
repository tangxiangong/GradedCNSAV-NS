import CNSAV.PositiveLimit

/-! Convergence along every pair of independently refining families, for the same nodes used by the counterexample. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {c : TimeChoice} {D : ℝ}
    {i m : ℕ}
variable {a b : ℝ} {L : ℕ → Level Ω A e} {grids : ℕ → Schedule T α G}

/-- The original problem on the given spatial family. The temporal
partition may be chosen independently at every level, without a
restriction on the ratio of the two resolutions. The same fixed
spatial realization works for all such choices. -/
theorem MeshFamily.converges (p : MeshFamily Ω κ β e) (lit : Literature Ω)
    (hκ : 1 ≤ κ) (hb : 0 < β) (hx : x ∈ free Ω) (hd : 0 < d) (hdT : d < T)
    (lo : (3:ℝ)/4 < α) (hi : α < 1) (G : ℝ) :
    ∃ (f : ℝ → Velocity Ω) (A : ℝ) (L : ℕ → Level Ω A e),
      PhysicalSolution x T f ∧ (∀ j, (L j).onMesh (p.mesh j)) ∧
      ∀ grids : ℕ → Schedule T α G, Tendsto (fun j => (grids j).size) atTop (𝓝 0) →
        Nonempty (∀ j, PredictedRun (L j) (grids j) x d) ∧
          ∀ z : ∀ j, PredictedRun (L j) (grids j) x d, ∀ a : ℝ, 0 < a → ∀ b : ℝ,
            Tendsto (fun j => (z j).maxError f a b) atTop (𝓝 0) := by
  obtain ⟨f,A,c,D,R,b₀,K,path,_,_,_,_,hf,_,h⟩ := convergence lit hκ hb hx hd hdT lo hi G
  choose l onMesh r using (fun j => h e _ _ (p.mesh j) (p.stable j))
  refine ⟨f,A,l,hf,onMesh,?_⟩
  intro s hs
  refine ⟨⟨fun j => Classical.choice ((r j).computed (s j))⟩,?_⟩
  intro z a ha b
  have hsize : (fun j => (l j).size)=p.size := funext fun j => (onMesh j).1
  exact positive_limit (fun j => (r j).estimates _ quarter_order)
    (fun j => Classical.choice (r j).mixed) z quarter_order.2 ha b (by rw [hsize]; exact p.small) hs

end CNSAV.Domain
