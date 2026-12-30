import CNSAV.DeficitSequence
import CNSAV.PhysicalSolution

/-! First-step failure on a strict subsequence of the prescribed spatial refinement, with all fixed-grid limits. -/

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

/-- One counterexample for every final time. With γ=1/T the minimum
of the exact scalar is independent of T. The spatial construction also
precedes the choice of finite element, grading or triangulations. -/
theorem universal_obstruction (Ω : Polygon) :
    ∃ (x : Velocity Ω) (Z : ℕ → Velocity Ω), ∀ T : ℝ, 0 < T →
      Obstruction x Z (exactSAV (1/T) T) := by
  obtain ⟨x,Z,o⟩ := obstruction (trace_density Ω) (Real.exp_pos (-1))
  refine ⟨x,Z,fun T ht => ?_⟩
  rw [exactSAV,neg_mul,div_mul_cancel₀ _ ht.ne']
  exact o

/-- Quantitative failure of the unpredicted method on the specified
mixed family. The construction includes both the fixed-time-mesh limit
and a joint diagonal. Temporal grids have the original grading. -/
structure Failure (L : ℕ → Level Ω A e) (x : Velocity Ω) (T α : ℝ) : Prop where
  /-- The small fixed datum and the normalized family of test fields. -/
  obstruction : ∃ Z, Obstruction x Z (exactSAV (1/T) T)
  /-- A physical solution exists for comparison at every positive time. -/
  solution : ∃ f, PhysicalSolution x T f
  /-- Uniform approximation of compact solenoidal sets by each projection. -/
  projections : ∀ S : Set (Velocity Ω), IsCompact S → S ⊆ free Ω →
    TendstoUniformlyOn (fun i x => (L i).lift x) id atTop S ∧
    TendstoUniformlyOn (fun i x => (L i).flux x) id atTop S
  /-- Strong limit of the doubly projected first advector. -/
  advector : Tendsto (fun i => (L i).flux ((L i).lift x)) atTop (𝓝 x)
  /-- Strong L¹ limit of the first convective stress. -/
  tensor : Tendsto (fun i => tensorMass Ω ((L i).lift x) ((L i).flux ((L i).lift x)))
    atTop (𝓝 (tensorMass Ω x x))
  /-- Weak-star limit of the test gradients as elements of the dual of L¹. -/
  gradients : ∀ z ∈ core Ω Plane, z ∈ free Ω →
    Tendsto (fun i => tensorDual (grad Ω ((L i).lift z)))
      atTop (𝓝 (tensorDual (grad Ω z)))
  /-- Weak convective limit for every smooth compact solenoidal test. -/
  weak : ∀ z ∈ core Ω Plane, z ∈ free Ω →
    Tendsto (fun n => (L n).trilinear z x x) atTop (𝓝 (weakLoad x x z))
  /-- The full lower limit of the Schur form is infinite at fixed k. -/
  growth : ∀ k : ℝ, ∀ hk : 0 < k, Tendsto (fun n => (L n).schur hk x) atTop atTop
  /-- The first scalar vanishes along the full family at every fixed partition. -/
  first : ∀ G : ℝ, ∀ g : Schedule T α G, ∀ b : ∀ j, Run (L j) g x,
    Tendsto (fun j => (b j).S 1) atTop (𝓝 0)
  /-- Actual joint refinement with the claimed scalar and velocity conclusions. -/
  diagonal : ∃ (grids : ℕ → Schedule T α 2) (j : ℕ → ℕ), DeficitSequence L grids x j

/-- Construct all limits using the same spatial data and refinement,
including the recovery of the physical solution up to the terminal point. -/
theorem unpredicted_failure (p : Refinement L)
    (o : Obstruction x Z (exactSAV (1/T) T)) (ns : ContinuousTheory Ω) (ht : 0 < T)
    (lo : (3:ℝ)/4 < α) (hi : α < 1) : Failure L x T α := by
  have d₀ := solenoidal_density Ω
  have hd := trace_density Ω
  obtain ⟨f,h⟩ := ns x o.datum
  obtain ⟨hf,hs⟩ := h (T+1) (ht.trans (lt_add_one _))
  obtain ⟨g,hg⟩ := Schedule.refining ht lo hi
  obtain ⟨j,hj⟩ := p.deficit_sequence d₀ hd o g hg
  exact ⟨⟨Z,o⟩,⟨f,hf.physical hs (L 0).boundedness o.datum ht (lt_add_one _)⟩,
    fun _ hs he => p.compact_projections d₀ hs he,
    p.advecting_limit d₀ o.datum,
    p.stress_limit d₀ o.datum o.datum tendsto_const_nhds tendsto_const_nhds,
    fun _ hz hp => p.weak_star hz hp,
    fun _ hz hp => p.first_load d₀ hd hz hp o.datum,
    fun _ hk => p.schur_growth d₀ hd o hk,
    fun _ g b => p.first_zero d₀ hd o g b,⟨g,j,hj⟩⟩

end CNSAV.Domain
