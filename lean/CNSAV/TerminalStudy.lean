import CNSAV.PositiveRates

/-! Terminal errors and successive time differences at unit time in a common finite element space. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g s : Schedule 1 α G} {f : ℝ → Velocity Ω}
variable {c : TimeChoice} {D : ℝ}
    {i m : ℕ}
variable (h : l.RatesAt x f 1 α G d c ε D) (w : MixedPath l x)
    (z : PredictedRun l g x d) (small : g.size ≤ c.step)

/-- Estimates proved with an enlarged grading constant apply to
all parent partitions with the smaller constant and identical nodes. -/
theorem Level.RatesAt.restrict_grade {H : ℝ} (h : l.RatesAt x f T α H d c ε D)
    (he : G ≤ H) : l.RatesAt x f T α G d c ε D := by
  refine ⟨h.spatial,?_⟩
  intro N t τ p w U Y S z
  exact h.partition (p.enlarge he) w z

include h w z small

/-- Terminal errors with no time weight, including the prescribed
exponential scalar and the true gradient of the endpoint error. -/
theorem Level.RatesAt.terminal :
    let i := g.N+2
    ‖z.U i-w.velocity 1‖ ≤ |c.rates.mass| *g.size^2 ∧
      ‖l.space.identify.symm (z.U i-w.velocity 1)‖ ≤ |c.rates.gradient| *g.size^2 ∧
      |z.S i-Real.exp (-1)| ≤ |c.rates.scalar| *g.size^2 := by
  have r := h.positive w z small (a := 1) zero_lt_one (m := g.N+2) (by omega)
    le_rfl g.grid.final.ge
  obtain ⟨h₁,h₂,_,h₃⟩ := r
  change ‖z.U (g.N+2)-w.velocity (g.t (g.N+2))‖ ≤ _ at h₁
  change ‖grad Ω (↑(z.U (g.N+2)-w.velocity (g.t (g.N+2))) : Velocity Ω)‖ ≤ _ at h₂
  rw [l.gradient] at h₂
  simp only [g.grid.final,Real.one_rpow,mul_one,exactSAV,div_one] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

/-- The error against a finite time reference and the successive
differences at fixed spatial level use the sum of both squared
maximum steps. The reference is itself a computed solution. -/
theorem Level.RatesAt.time_difference (y : PredictedRun l s x d) (hs : s.size ≤ c.step) :
    let v := z.U (g.N+2)-y.U (s.N+2)
    ‖v‖ ≤ |c.rates.mass| *(g.size^2+s.size^2) ∧
      ‖grad Ω (v : Velocity Ω)‖ ≤ |c.rates.gradient| *(g.size^2+s.size^2) := by
  obtain ⟨hz,hg,_⟩ := h.terminal w z small
  obtain ⟨hy,hk,_⟩ := h.terminal w y hs
  intro v
  rw [show v=z.U (g.N+2)-w.velocity 1-(y.U (s.N+2)-w.velocity 1) by
    rw [sub_sub_sub_cancel_right],l.gradient,map_sub,mul_add,mul_add]
  exact ⟨(norm_sub_le _ _).trans (add_le_add hz hy),
    (norm_sub_le _ _).trans (add_le_add hg hk)⟩

end CNSAV.Domain
