import CNSAV.Convergence

/-! Identification of the abstract gradient and dual norms, maximum stability and both midpoint estimates. -/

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

/-- The squared negative norm is the squared gradient of the
discrete inverse Stokes solution for the given velocity. -/
theorem Level.negative (l : Level Ω A e) (v : l.space.mass) :
    TimeWeightedEnergy.negSq (Paper.stokes l.space.identify) v=
      ‖grad Ω ((Paper.stokes l.space.identify).symm v : Velocity Ω)‖^2 := by
  rw [l.gradient,← stokesOperator_energy,← stokes_apply,LinearEquiv.apply_symm_apply]
  rfl

namespace Level.RatesAt
variable (h : l.RatesAt x f T α G d c ε D) (w : MixedPath l x) (z : PredictedRun l g x d)
    (small : g.size ≤ c.step)
include h w z small

/-- The nodal stability assertion with an actual maximum and the
full dissipation of all nodes, including both starts. -/
theorem maximum :
    (Finset.Icc 1 (g.N+2)).sup' (Finset.nonempty_Icc.mpr (by omega))
      (fun i => g.t i*‖grad Ω (z.U i : Velocity Ω)‖^2)+
      (∑ i ∈ Finset.range (g.N+2), k g.t (i+1)*‖grad Ω (z.U (i+1) : Velocity Ω)‖^2)
        ≤ c.rates.stability := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc 1 (g.N+2))
    (Finset.nonempty_Icc.mpr (by omega)) (fun i => g.t i*‖grad Ω (z.U i : Velocity Ω)‖^2)
  rw [he]
  simp only [l.gradient]
  exact (h.fully g w z small).stable i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2

/-- The gradient error at the node, at the true midpoint of this
interval, and integrated over the whole suffix of midpoint errors. -/
theorem gradients (hm : 1 ≤ m) (hi : m ≤ g.N+2) :
    let mid := fun i => stageValue (cutoff g.N g.t d) g.t z.U i-
      w.velocity ((g.t (i-1)+g.t i)/2)
    ‖grad Ω (↑(z.U m)-↑(w.velocity (g.t m)))‖ ≤ c.rates.gradient*(k g.t m)^2*
      (g.t m)^(-(5/2:ℝ)) ∧
    ‖grad Ω (mid m : Velocity Ω)‖ ≤ c.rates.midpoint*(k g.t m)^2*(g.t m)^(-(5/2:ℝ)) ∧
    Real.sqrt (∑ i ∈ Finset.Icc m (g.N+2), k g.t i*‖grad Ω (mid i : Velocity Ω)‖^2) ≤
      c.rates.integrated*(k g.t m)^2*(g.t m)^(-(2:ℝ)) := by
  intro mid
  have a := h.fully g w z small
  change ‖grad Ω ((z.U m-w.velocity (g.t m) : l.space.mass) : Velocity Ω)‖ ≤ _ ∧ _
  simp only [l.gradient]
  exact ⟨a.gradient m hm hi,a.midpoint m hm hi,a.integrated m hm hi⟩

end Level.RatesAt

end CNSAV.Domain
