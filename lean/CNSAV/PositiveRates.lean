import CNSAV.PhysicalGradients
import CNSAV.PositiveInterval

/-! Physical second-order estimates on arbitrary positive-time intervals without alignment or mesh coupling. -/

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
variable {a : ℝ}
namespace Level.RatesAt
variable (h : l.RatesAt x f T α G d c ε D) (w : MixedPath l x) (z : PredictedRun l g x d)
    (small : g.size ≤ c.step)
include h w z small

/-- The combined bound in actual inverse, mass and gradient norms.
The stage of the nodal error occurs here, before the midpoint
consistency step. -/
theorem weighted_error (hm : 1 ≤ m) (hi : m ≤ g.N+2) :
    let E := fun i => z.U i-w.velocity (g.t i)
    ‖grad Ω ((Paper.stokes l.space.identify).symm (E m) : Velocity Ω)‖^2+
      g.t m*‖(E m : Velocity Ω)‖^2+
      (∑ n ∈ Finset.range m, k g.t (n+1)*(‖(E (n+1) : Velocity Ω)‖^2+
        g.t (n+1)*‖grad Ω (↑(stageValue (cutoff g.N g.t d) g.t E (n+1)) : Velocity Ω)‖^2))
      ≤ c.rates.energy*(k g.t m)^4*(g.t m)^(-(3:ℝ)) := by
  intro E
  have h₀ := (h.fully g w z small).combined m hm hi
  rw [nodalEnergy,l.negative,l.gradient] at h₀
  simp only [mul_add,← mul_assoc,l.gradient]
  exact h₀

/-- Order two in the actual maximum time step for all positive-time
velocity and gradient errors, and the scalar error. -/
theorem positive (ha : 0 < a) (hm : 1 ≤ m) (hi : m ≤ g.N+2) (ht : a ≤ g.t m) :
    ‖(z.U m : Velocity Ω)-↑(w.velocity (g.t m))‖ ≤
      |c.rates.mass| *a^(-(2:ℝ))*g.size^2 ∧
    ‖grad Ω (↑(z.U m)-↑(w.velocity (g.t m)))‖ ≤
      |c.rates.gradient| *a^(-(5/2:ℝ))*g.size^2 ∧
    ‖grad Ω (↑(stageValue (cutoff g.N g.t d) g.t z.U m)-
      ↑(midAt g.t w.velocity m))‖ ≤ |c.rates.midpoint| *a^(-(5/2:ℝ))*g.size^2 ∧
    |z.S m-exactSAV (1/T) (g.t m)| ≤ |c.rates.scalar| *g.size^2 := by
  have hh := h.fully g w z small
  have hg := h.gradients w z small hm hi
  refine ⟨g.positive ha hm hi ht (by norm_num) (hh.velocity m hm hi),
    g.positive ha hm hi ht (by norm_num) hg.1,g.positive ha hm hi ht (by norm_num) hg.2.1,?_⟩
  obtain ⟨hp,hk⟩ := g.increment hm hi
  exact (hh.scalar m hm hi).trans (mul_le_mul (le_abs_self _)
    (pow_le_pow_left₀ hp.le hk _) (sq_nonneg _) (abs_nonneg _))

/-- The integrated gradient estimate with the exact length of
each intersection, including the interval containing the initial
point of the observation window. -/
theorem positive_stages (ha : 0 < a) (ha' : a ≤ T) :
    Real.sqrt (∑ i ∈ Finset.Icc 1 (g.N+2), g.overlap a i*
      ‖grad Ω (↑(stageValue (cutoff g.N g.t d) g.t z.U i)-
        ↑(midAt g.t w.velocity i))‖^2) ≤ |c.rates.integrated| *a^(-(2:ℝ))*g.size^2 :=
  g.restrict_sum ha ha' _ (fun _ hm hi => (h.gradients w z small hm hi).2.2)

/-- The spatial and temporal coefficients stay separated when the
two resolutions vary independently on a positive-time interval. -/
theorem positive_total (he : ε < 1/2) (ha : 0 < a)
    (hm : 1 ≤ m) (hi : m ≤ g.N+2) (ht : a ≤ g.t m) :
    ‖(z.U m : Velocity Ω)-f (g.t m)‖ ≤
      |D| *a^(-1+ε)*l.size^(2-2*ε)+|c.rates.mass| *a^(-(2:ℝ))*g.size^2 := by
  have hs := (l.triangulation.shape l.triangulation.largest.choose).pos
  have ht' := ha.trans_le ht
  apply ((h.fully g w z small).total m hm hi).trans
  refine add_le_add ?_ (g.positive ha hm hi ht (by norm_num) le_rfl)
  rw [mul_right_comm |D|]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    (Real.rpow_le_rpow_of_nonpos ha ht (by linarith)) (by positivity) (by positivity)

end Level.RatesAt

end CNSAV.Domain
