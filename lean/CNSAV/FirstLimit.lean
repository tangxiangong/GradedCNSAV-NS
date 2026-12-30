import CNSAV.FirstScalar

/-! Vanishing of the unpredicted first scalar for fixed temporal grids and strict diagonal extraction. -/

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

variable (p : Refinement L) (d₀ : TestDense (helm Ω) (core Ω Plane))
    (hd : TraceDensity Ω) (o : Obstruction x Z (exactSAV (1/T) T))
include p d₀ hd o

/-- The Schur scale diverges for every fixed temporal partition.
The test sequence and its gradient bound are independent of the partition. -/
theorem Refinement.scale_growth (g : Schedule T α G) :
    Tendsto (fun j => (L j).schurScale g x) atTop atTop := by
  have h : Tendsto (fun j => Real.sqrt ((L j).schur g.first x)) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [(p.schur_growth d₀ hd o g.first).eventually (eventually_ge_atTop (r^2))]
      with j hj
    exact Real.le_sqrt_of_sq_le hj
  exact h.const_mul_atTop (mul_pos g.first (show 0 < beta (1/T) g.t 0 from Real.exp_pos _))

/-- Uniformity of the first scalar limit over every solution of the
finite-dimensional comparison equations, at a fixed first step. -/
theorem Refinement.first_small (g : Schedule T α G) (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ b : Run (L j) g x, |b.S 1| < δ := by
  filter_upwards [(p.scale_growth d₀ hd o g).eventually
    (eventually_gt_atTop (max 1 ((1+‖x‖)/δ)))] with j h b
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp h
  apply b.fraction.trans_lt
  rw [div_lt_iff₀ (by positivity)]
  have hy := zero_lt_one.trans h₁
  have hz := mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp h₂) hy
  linarith only [h₁,hz,hδ]

/-- Actual first-step convergence to zero along the full original
spatial family, for any fixed admissible time partition. -/
theorem Refinement.first_zero (g : Schedule T α G) (b : ∀ j, Run (L j) g x) :
    Tendsto (fun j => (b j).S 1) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [p.first_small d₀ hd o g hδ] with j hj
  rw [Real.dist_eq,sub_zero]
  exact hj (b j)

/-- A strictly increasing diagonal from the prescribed family, with
quantitative upper bounds on both the spatial size and the first
scalar. Every run on the chosen levels has the full deficit. -/
theorem Refinement.strict_diagonal (grids : ℕ → Schedule T α G) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ n, (L (j n)).size < 1/((n:ℝ)+1) ∧
      ∀ b : Run (L (j n)) (grids n) x, |b.S 1| < 1/((n:ℝ)+1) ∧ b.deficit := by
  refine extraction_forall_of_eventually (P := fun n j => (L j).size < 1/((n:ℝ)+1) ∧
    ∀ b : Run (L j) (grids n) x, |b.S 1| < 1/((n:ℝ)+1) ∧ b.deficit) ?_
  intro n
  have h : 0 < 1/((n:ℝ)+1) := by positivity
  filter_upwards [p.small.eventually (gt_mem_nhds h),p.first_small d₀ hd o (grids n) h,
    p.deficit d₀ hd (grids n) o] with j hj hb hc
  exact ⟨hj,fun b => ⟨hb b,hc b⟩⟩

end CNSAV.Domain
