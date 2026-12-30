import CNSAV.FeedbackIntegral

/-! Orthogonality and the minimum of the two projected velocity errors in the nonlinear integral. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {s : ℝ} {y : Velocity Ω}

/-- Pythagoras for the solenoidal RT projection on any ambient
velocity. Its residual is contractive even for nonsolenoidal input. -/
theorem Level.flux_residual (l : Level Ω A e) (x : Velocity Ω) :
    ‖x-l.flux x‖^2+‖l.flux x‖^2=‖x‖^2 ∧ ‖x-l.flux x‖ ≤ ‖x‖ := by
  have h := norm_add_sq_real (x-l.flux x) (l.flux x)
  rw [sub_add_cancel,l.rt.test x _ (l.rt.localShape _) (l.rt.solenoidal _),
    mul_zero,add_zero] at h
  exact ⟨h.symm,(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq h.symm)⟩

/-- The exact smaller of the mass and quadratic RT errors at a positive
time. The weighted H² norm and mass have the same bound R and the
interpolation coefficient is common to the entire mesh family. -/
theorem Level.flux_consistency (l : Level Ω A e)
    (p : PairAt (fields l.boundedness) (helm Ω) l.flux R s x y)
    (he : ε ∈ Ioo (0:ℝ) 1) (hh : 0 < l.size) (hs : 0 < s) (hc : 0 ≤ C)
    (approx : ∀ v ∈ strong Ω, helm Ω v=v → ‖v-l.flux v‖ ≤ C*l.size^2*strongNorm v) :
    let m := min ‖x‖ (C*l.size^2*strongNorm x)
    ‖x-l.flux x‖ ≤ m ∧ m ≤ Spatial.fluxCost C R*layer ε l.size s := by
  intro m
  have hm : ‖x-l.flux x‖ ≤ m := le_min (l.flux_residual x).2 (approx x p.reg p.sol)
  have hR := (norm_nonneg _).trans p.first
  refine ⟨hm,layer_of_min hs hh he.1 he.2 ((norm_nonneg _).trans hm) ?_ ?_⟩
  · have h₁ : m ≤ R := (min_le_left _ _).trans p.first
    unfold Spatial.fluxCost
    linarith only [h₁,hR,mul_nonneg hc hR]
  · have h₂ : s*strongNorm x ≤ R := p.smooth
    have h₃ : m ≤ C*l.size^2*strongNorm x := min_le_right _ _
    unfold Spatial.fluxCost
    linarith only [mul_le_mul_of_nonneg_left h₃ hs.le,
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C*l.size^2 by positivity),
      mul_nonneg hR (sq_nonneg l.size)]

end CNSAV.Domain
