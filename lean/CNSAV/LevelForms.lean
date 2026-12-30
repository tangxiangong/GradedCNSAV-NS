import CNSAV.LevelEstimates

/-! Lifting the two tested discrete terms to the physical mass
space. Their continuity constants on a fixed test are independent
of the mesh. -/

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

/-- The actual mass projection as an endomorphism of L². -/
noncomputable def Level.lift (l : Level Ω A e) := ambient l.space.mass.subtypeₗᵢ

/-- Contractivity in ambient coordinates. -/
theorem Level.lift_bound (l : Level Ω A e) (u : Velocity Ω) : ‖l.lift u‖ ≤ ‖u‖ :=
  l.contraction u

/-- The physical projected diffusion form. -/
theorem Level.form (l : Level Ω A e) (z u : Velocity Ω) :
    l.diffusion z u=⟪grad Ω (l.lift u),grad Ω (l.lift z)⟫ := l.diffusion_pair z u

/-- The transported velocity remains in an L² slot after using
the exact RT cancellation. -/
theorem Level.Estimates.transport (a : l.Estimates) (hd : TraceDensity Ω)
    (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω) (u v : Velocity Ω) :
    l.trilinear z u v=weakLoad (l.flux (l.lift u)) (l.lift v) (l.lift z) := by
  exact (l.trilinear_pair hd z u v).trans
    (weakLoad_advect (l.scheme.flux.bounded _) (a.gradient z hz hp).1 _).symm

/-- Lipschitz bound for the linear term on arbitrary L² inputs. -/
theorem Level.Estimates.linear (a : l.Estimates) (hz : z ∈ Domain.strong Ω) (hp : z ∈ free Ω)
    (u v : Velocity Ω) :
    |l.diffusion z u-l.diffusion z v| ≤ ‖u-v‖*(imageCost A*strongNorm z) := by
  rw [diffusion,diffusion,stokesOperator_symmetric,stokesOperator_symmetric,
    ← inner_sub_left,← map_sub]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
    (l.contraction _) (a.image z hz hp) (norm_nonneg _) (norm_nonneg _))

/-- Lipschitz bound for the quadratic term on bounded mass balls. -/
theorem Level.Estimates.quadratic (a : l.Estimates) (hd : TraceDensity Ω)
    (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω) (u v : Velocity Ω) :
    |l.trilinear z u u-l.trilinear z v v| ≤ testCost A z*‖u-v‖*(‖u‖+‖v‖) := by
  rw [a.transport hd hz hp,a.transport hd hz hp]
  have ht := (a.gradient z hz hp).2
  have hg : normAt 0 (grad Ω (l.lift z)) ≤ testCost A z := ht
  have hn := normAt_nonneg 0 (grad Ω (l.lift z))
  have he := weakLoad_difference (z := l.lift z) (a.gradient z hz hp).1
    (l.flux (l.lift u)) (l.lift u) (l.flux (l.lift v)) (l.lift v)
  rw [← map_sub,← map_sub] at he
  have h (x : Velocity Ω) : ‖l.flux (l.lift x)‖ ≤ ‖x‖ :=
    (l.scheme.flux.mass _).trans (l.lift_bound _)
  refine he.trans ?_
  calc
    _ ≤ ‖u-v‖*testCost A z*‖u‖+‖v‖*testCost A z*‖u-v‖ := by
      exact add_le_add
        (mul_le_mul (mul_le_mul (h _) hg hn (norm_nonneg _)) (l.lift_bound _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hn.trans hg)))
        (mul_le_mul (mul_le_mul (h _) hg hn (norm_nonneg _)) (l.lift_bound _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hn.trans hg)))
    _ = _ := by ring

end CNSAV.Domain
