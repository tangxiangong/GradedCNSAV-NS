import CNSAV.ScalarLimit
import CNSAV.MixedFailure

/-! A single datum for all meshes, both elements and all final times, with predicted and unpredicted trajectories on exactly the same diagonal. -/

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
open StartupLoss
variable {Z : ℕ → Velocity Ω} {k δ : ℝ}

/-- The predicted method converges on each subsequence witnessing the
failure of the unpredicted scheme, with no change to either mesh, the
element, the datum, or the exact solution. -/
structure PredictionComparison (L : ℕ → Level Ω A e) (grids : ℕ → Schedule T α G)
    (x : Velocity Ω) (f : ℝ → Velocity Ω) (d : ℝ) (j : ℕ → ℕ) : Prop where
  /-- Both unpredicted failures occur along this very subsequence. -/
  unpredicted : DeficitSequence L grids x j
  /-- The same fixed interval and lower bound for all physical mixed solutions. -/
  physical : MixedFailure L grids x f j
  /-- The corresponding predicted equations are solvable at every level. -/
  computed : Nonempty (∀ n, PredictedRun (L (j n)) (grids n) x d)
  /-- Uniform convergence at every positive time window. -/
  velocity : ∀ z : ∀ n, PredictedRun (L (j n)) (grids n) x d, ∀ s : ℝ, 0 < s → ∀ t : ℝ,
    Tendsto (fun n => (z n).maxError f s t) atTop (𝓝 0)
  /-- Convergence of the final scalar. -/
  scalar : ∀ z : ∀ n, PredictedRun (L (j n)) (grids n) x d,
    Tendsto (fun n => (z n).S ((grids n).N+2)) atTop (𝓝 (exactSAV (1/T) T))

/-- The predicted and unpredicted conclusions on a family p for x.
The subsequence may depend on the prescribed time refinement, but
the spatial levels and exact solution are fixed first. -/
def ComparisonOn (p : MeshFamily Ω κ β e) (x : Velocity Ω) (T d α G : ℝ) : Prop :=
  ∃ (f : ℝ → Velocity Ω) (A : ℝ) (L : ℕ → Level Ω A e),
    PhysicalSolution x T f ∧ (∀ i, (L i).onMesh (p.mesh i)) ∧ Failure L x T α ∧
    ∀ grids : ℕ → Schedule T α G, Tendsto (fun n => (grids n).size) atTop (𝓝 0) →
      ∃ j, PredictionComparison L grids x f d j

/-- Apply the uniform estimates to the very levels selected by the
unpredicted obstruction. The continuous equation supplies a solution
for the original failure statement on this polygon. -/
theorem UniformConvergence.compare (r : UniformConvergence x κ β T d α G)
    (p : MeshFamily Ω κ β e) (o : Obstruction x Z (exactSAV (1/T) T))
    (eqn : ContinuousTheory Ω) (ht : 0 < T) (lo : (3:ℝ)/4 < α) (hi : α < 1) :
    ComparisonOn p x T d α G := by
  obtain ⟨f,A,c,D,R,b₀,K,path,_,_,_,_,hf,_,all⟩ := r
  choose L hm r using fun j => all e _ _ (p.mesh j) (p.stable j)
  have eq : (fun j => (L j).size)=p.size := funext fun j => (hm j).1
  have ref : Refinement L := ⟨by rw [eq]; exact p.small,fun j => (r j).projection⟩
  refine ⟨f,A,L,hf,hm,unpredicted_failure ref o eqn ht lo hi,?_⟩
  intro grids hg
  obtain ⟨j,hj⟩ := ref.deficit_sequence (solenoidal_density Ω) (trace_density Ω) o grids hg
  let w := fun n => Classical.choice (r (j n)).mixed
  have estimates := fun n => (r (j n)).estimates _ quarter_order
  refine ⟨j,hj,hj.physical (fun n => (r (j n)).algorithm) hf.toSolution,
    ⟨fun n => Classical.choice ((r (j n)).computed (grids n))⟩,?_,?_⟩
  · intro z s hs t
    exact positive_limit (L := L ∘ j) estimates w z quarter_order.2 hs t hj.space hg
  · intro z
    exact predicted_terminal_limit (L := L ∘ j) estimates w z hg

/-- The obstruction is chosen before any background results P are
used and before either spatial family or time horizon is fixed. -/
def MeshComparison (Ω : Polygon) (P : Prop) : Prop :=
  ∃ x ∈ free Ω, ∀ (κ β : ℝ) (e : Element) (p : MeshFamily Ω κ β e),
    P → 1 ≤ κ → 0 < β →
    ∀ T d α G : ℝ, 0 < d → d < T → (3:ℝ)/4 < α → α < 1 →
    ComparisonOn p x T d α G

/-- A common fixed initial value, chosen on the polygon alone, for
every pair of methods. It gives the quantitative first-step obstruction
and the comparison on any prescribed refining time sequence, using
subsequences of the same mixed meshes. -/
theorem ArticleInputs.prediction_comparison (Ω : Polygon) : MeshComparison Ω (ArticleInputs Ω) := by
  obtain ⟨x,Z,hx⟩ := universal_obstruction Ω
  refine ⟨x,(hx 1 zero_lt_one).datum,?_⟩
  intro κ β e p lit hκ hβ T d α G hd hdT lo hi
  have o := hx T (hd.trans hdT)
  exact (lit.convergence hκ hβ o.datum hd hdT lo hi G).compare p o lit.equation (hd.trans hdT) lo hi

/-- Comparison on arbitrary mixed mesh families with the background
reduced to two elliptic shifts and one product inequality. -/
theorem prediction_comparison (Ω : Polygon) : MeshComparison Ω (Literature Ω) := by
  obtain ⟨x,Z,hx⟩ := universal_obstruction Ω
  refine ⟨x,(hx 1 zero_lt_one).datum,?_⟩
  intro κ β e p lit hκ hβ T d α G hd hdT lo hi
  have o := hx T (hd.trans hdT)
  exact (convergence lit hκ hβ o.datum hd hdT lo hi G).compare p o lit.equation (hd.trans hdT) lo hi

end CNSAV.Domain
