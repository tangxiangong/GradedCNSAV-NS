import CNSAV.FirstLimit
import CNSAV.VelocityFailure

/-! Quantitative failure of the scalar and velocity for every unpredicted run on the chosen diagonal. -/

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

/-- A diagonal of the given spatial and temporal families, recording
the actual size of each selected mesh and the behavior of every run.
The choice of indices is independent of the solution used for comparison. -/
structure DeficitSequence (L : ℕ → Level Ω A e) (grids : ℕ → Schedule T α G)
    (x : Velocity Ω) (j : ℕ → ℕ) : Prop where
  /-- Spatial indices form a subsequence of the given refinement. -/
  increasing : StrictMono j
  /-- A quantitative refinement bound at every selected level. -/
  size : ∀ n, (L (j n)).size < 1/((n:ℝ)+1)
  /-- Spatial diameters vanish. -/
  space : Tendsto (fun n => (L (j n)).size) atTop (𝓝 0)
  /-- The actual maximum time steps vanish. -/
  time : Tendsto (fun n => (grids n).size) atTop (𝓝 0)
  /-- The family of comparison runs is inhabited. -/
  computed : Nonempty (∀ n, Run (L (j n)) (grids n) x)
  /-- The first scalar tends to zero also on this diagonal. -/
  first : ∀ z : ∀ n, Run (L (j n)) (grids n) x,
    Tendsto (fun n => (z n).S 1) atTop (𝓝 0)
  /-- Quantitative bound for the greatest positive scalar at every level. -/
  maximum : ∀ n, ∀ b : Run (L (j n)) (grids n) x,
    b.maxScalar^2 ≤ 1+‖x‖^2-|b.S 1-1|^2 ∧ b.maxScalar ≤ exactSAV (1/T) T/2
  /-- Uniform loss at the final time in particular. -/
  terminal : ∀ z : ∀ n, Run (L (j n)) (grids n) x,
    ¬ Tendsto (fun n => (z n).S ((grids n).N+2)) atTop (𝓝 (exactSAV (1/T) T))
  /-- The velocity fails uniformly on a closed interior time interval. -/
  velocity : ∀ z : ∀ n, Run (L (j n)) (grids n) x, ∀ f, Solution x T f →
    ∃ s t₁, 0 < s ∧ s < t₁ ∧ t₁ < T ∧
      (∃ ε, 0 < ε ∧ ∀ᶠ n in atTop, ε < (z n).maxError f s t₁) ∧
      ¬ Tendsto (fun n => (z n).maxError f s t₁) atTop (𝓝 0)

/-- The loss persists for arbitrarily chosen refining time schedules.
No hypothesis on the relative speed of the two input families is used. -/
theorem Refinement.deficit_sequence (p : Refinement L)
    (d₀ : TestDense (helm Ω) (core Ω Plane)) (hd : TraceDensity Ω)
    (o : Obstruction x Z (exactSAV (1/T) T)) (grids : ℕ → Schedule T α G)
    (fine : Tendsto (fun n => (grids n).size) atTop (𝓝 0)) :
    ∃ j, DeficitSequence L grids x j := by
  obtain ⟨j,hj,h⟩ := p.strict_diagonal d₀ hd o grids
  have hL : Refinement (L ∘ j) := ⟨p.small.comp hj.tendsto_atTop,fun n => p.estimates (j n)⟩
  have loss (n : ℕ) (z : Run (L (j n)) (grids n) x) := ((h n).2 z).2
  refine ⟨j,hj,fun n => (h n).1,hL.small,fine,
    ⟨fun n => Classical.choice (run_exists _ _ _)⟩,?_,
    fun n b => ⟨b.jump_bound,b.scalar_max (loss n b)⟩,?_,?_⟩
  · intro z
    exact squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans ((h n).2 (z n)).1.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · intro z hz
    have hh := half_pos (Schedule.floor_pos T)
    obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hz _ hh).exists
    rw [Real.dist_eq] at hn
    exact (not_lt_of_ge ((z n).terminal_gap (loss n (z n)))) hn
  · intro z f hf
    exact hL.velocity_failure d₀ hd o hf fine z (fun n => loss n (z n))

end CNSAV.Domain
