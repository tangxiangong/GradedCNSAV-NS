import CNSAV.MomentumLimit

/-! Uniform positive-time failure of the unpredicted velocities
under the scalar deficit. The test and the interval are independent
of both mesh sequences. -/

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
variable {k a C : ℝ} {Z : ℕ → Velocity Ω} {τ α A₀ T : ℝ} {N : ℕ} {t : ℕ → ℝ}
variable {g : Schedule T α A₀} {n m : ℕ}
variable {η ρ δ ε : ℝ} {f : ℝ → Velocity Ω}
variable {s t₁ : ℝ} {grids : ℕ → Schedule T α A₀}

/-- A nodal-error tolerance small enough both for the history
and to distinguish the two summed increments. -/
theorem positive_tolerance {r : ℝ} (hr : 0 < r) (hη : 0 < η) (hδ : 0 < δ)
    (z : Velocity Ω) : ∃ ε, 0 < ε ∧ ε ≤ r ∧ 2*ε*‖z‖ < η*(δ/4) := by
  let ε := min r (η*(δ/4)/(4*(1+‖z‖)))
  have he : 0 < ε := by unfold ε; positivity
  have hu : ε ≤ η*(δ/4)/(4*(1+‖z‖)) := min_le_right _ _
  have ht := (le_div_iff₀ (by positivity)).mp hu
  exact ⟨ε,he,min_le_left _ _,by linarith only [he,ht,mul_nonneg he.le (norm_nonneg z)]⟩

/-- An arbitrary pair of refining grids with the scalar deficit
has a fixed inner interval where the nodal velocity error is
bounded away from zero on the entire tail. -/
theorem Refinement.velocity_failure (p : Refinement L) (d : TestDense (helm Ω) (core Ω Plane))
    (hd : TraceDensity Ω) (o : Obstruction x Z a) (a₁ : Solution x T f)
    (fine : Tendsto (fun j => (grids j).size) atTop (𝓝 0))
    (b : ∀ j, Run (L j) (grids j) x) (loss : ∀ j, (b j).deficit) :
    ∃ s t₁, 0 < s ∧ s < t₁ ∧ t₁ < T ∧
      (∃ ε, 0 < ε ∧ ∀ᶠ j in atTop, ε < (b j).maxError f s t₁) ∧
      ¬ Tendsto (fun j => (b j).maxError f s t₁) atTop (𝓝 0) := by
  obtain ⟨C,η,ρ,h⟩ := p.separation d hd (o.smooth 0) (o.constraint 0) o.datum o.positive
  have hn := nodeRadius_pos T α A₀ h.radius
  obtain ⟨σ,hσ,positive⟩ := positive_near o.positive
  obtain ⟨δ,hδ,hδ',hnear⟩ := a₁.initial_ball (grids 0).grid.final_pos (lt_min hn hσ)
  have hc := fun r hr => (le_min_iff.mp (hnear r hr)).1
  obtain ⟨ε,he,he₁,he₂⟩ := positive_tolerance hn h.gap hδ (Z 0)
  have hv : ∀ᶠ j in atTop, ε < (b j).maxError f (δ/4) δ := by
    filter_upwards [h.discrete,fine.eventually (gt_mem_nhds (show 0 < δ/8 by positivity))]
      with j hj hstep
    exact (b j).error_max ((b j).interior_error (loss j) a₁ hd (o.smooth 0) (o.constraint 0)
      hδ hδ' h.gap h.radius he₁ he₂ hc h.exact hj hstep.le)
  refine ⟨δ/4,δ,by positivity,by linarith,hδ',⟨ε,he,hv⟩,?_⟩
  intro herr
  have hloc : LocalComparison b f (δ/2) δ :=
    ⟨half_pos hδ,half_lt_self hδ,hδ',a₁,fine,by rwa [show δ/2/2=δ/4 by ring]⟩
  apply hloc.impossible p d hd (o.smooth 0) (o.constraint 0) loss (half_pos o.positive)
  intro r hr
  exact positive _ (le_min_iff.mp (hnear r ⟨(half_pos hδ).le.trans hr.1,hr.2⟩)).2

end CNSAV.Domain
