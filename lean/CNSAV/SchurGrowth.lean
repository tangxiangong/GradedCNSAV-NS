import CNSAV.SchurLoad

/-! The lower limit of the actual Schur form and the
Euler loss threshold on a fixed temporal partition. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
open Paper
variable {e : Element} {l : Level Ω A e} {z₁ : Velocity Ω}
    {L : ℕ → Level Ω A e} {i₁ : ℕ}
open StartupLoss
variable {k a C : ℝ} {Z : ℕ → Velocity Ω} {τ α A₀ T : ℝ} {N : ℕ} {t : ℕ → ℝ}

variable (p : Refinement L) (d : TestDense (helm Ω) (core Ω Plane))
    (hd : TraceDensity Ω) (o : Obstruction x Z a)
include p d hd o

/-- Divergence for every fixed positive first step. The spatial
test is chosen after specifying the desired lower bound and before
letting the mesh diameter vanish. -/
theorem Refinement.schur_growth (hk : 0 < k) :
    Tendsto (fun n => (L n).schur hk x) atTop atTop := by
  obtain ⟨C,hc,hb⟩ := o.bound
  refine tendsto_atTop.2 (fun R => ?_)
  obtain ⟨j,hj⟩ := (o.growth.eventually (eventually_gt_atTop
    (Real.sqrt (R*schurCost A k C)))).exists
  have h := p.first_load d hd (o.smooth j) (o.constraint j) o.datum
  filter_upwards [h.eventually (lt_mem_nhds hj)] with n hn
  apply le_of_mul_le_mul_right _ (schurCost_pos hk hc A)
  exact (Real.lt_sq_of_sqrt_lt hn).le.trans ((p.estimates n).schur_test hk x
    (core_strong Ω (o.smooth j)).1 (o.constraint j) (hb j))

/-- The large-Schur condition of the Euler fraction is eventually
satisfied on an arbitrary spatial refinement for a fixed partition. -/
theorem Refinement.large (g : Partition N t τ α A₀ T) (ha : 0 < a) :
    let h₁ := g.grading.time_pos le_rfl (by omega : 1 ≤ N+2)
    ∀ᶠ n in atTop, 16*(1+‖x‖) ≤ a^2*(t 1*beta (1/T) t 0*Real.sqrt ((L n).schur h₁ x)) := by
  intro h₁
  have hg : Tendsto (fun n => Real.sqrt ((L n).schur h₁ x)) atTop atTop := by
    refine tendsto_atTop.2 (fun r => ?_)
    filter_upwards [(p.schur_growth d hd o h₁).eventually (eventually_ge_atTop (r^2))]
      with n hn
    exact Real.le_sqrt_of_sq_le hn
  have hb : 0 < beta (1/T) t 0 := Real.exp_pos _
  exact ((hg.const_mul_atTop (mul_pos h₁ hb)).const_mul_atTop (pow_pos ha 2)).eventually
    (eventually_ge_atTop _)

end CNSAV.Domain
