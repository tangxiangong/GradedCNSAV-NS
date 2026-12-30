import CNSAV.WeakStress
import CNSAV.DiffusionTest

/-! The weak limit in the first-step counterexample. Both
projections are applied to the actual fixed initial velocity. The
argument also supplies a diffusion limit with no derivative of the
initial datum. -/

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
variable (p : Refinement L) (d : TestDense (helm Ω) (core Ω Plane)) (hd : TraceDensity Ω)
    (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω) (hx : x ∈ free Ω)
include p d hd hz hp hx

/-- Convergence of the tested diffusion on fixed rough velocities
by the uniform bound on the projected Stokes image. -/
theorem Refinement.diffusion :
    Tendsto (fun n => (L n).diffusion z x) atTop (𝓝 ⟪-laplace Ω z,x⟫) := by
  have hs := p.compact_diffusion d hd (core_strong Ω hz) hp
    (isCompact_singleton (x := x)) (singleton_subset_iff.mpr hx)
  exact hs.tendsto_at (mem_singleton x)

/-- Equation (sav-weak-limit), valid along every spatial refinement.
The uniform bound on the gradient is used only with this fixed test. -/
theorem Refinement.first_load :
    Tendsto (fun n => (L n).trilinear z x x) atTop (𝓝 (weakLoad x x z)) := by
  exact p.load_limit d hz hp hd hx hx tendsto_const_nhds tendsto_const_nhds

end CNSAV.Domain
