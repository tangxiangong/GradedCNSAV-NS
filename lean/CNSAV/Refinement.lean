import CNSAV.LevelForms
import CNSAV.InitialObstruction
import CNSAV.SolenoidalApprox

/-! Convergence on smooth solenoidal inputs for the mixed projection and its diffusion pairing. -/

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

/-- An arbitrary sequence of actual spatial levels, with
approximation estimates shared across the sequence. -/
structure Refinement (L : ℕ → Level Ω A e) : Prop where
  /-- Mesh diameters vanish. -/
  small : Tendsto (fun n => (L n).size) atTop (𝓝 0)
  /-- Mixed approximation estimates at each level. -/
  estimates : ∀ n, (L n).Estimates

variable (p : Refinement L)
include p

/-- First-order and second-order spatial consistency for each
strong constrained field, as limits in mass and energy. -/
theorem Refinement.project (hy : y ∈ strong Ω) (hs : y ∈ free Ω) :
    Tendsto (fun n => (L n).lift y) atTop (𝓝 y) ∧
      Tendsto (fun n => grad Ω ((L n).lift y)) atTop (𝓝 (grad Ω y)) := by
  have h (n : ℕ) : ‖y-(L n).lift y‖+(L n).size*‖grad Ω (y-(L n).lift y)‖ ≤
      projectionCost A*(L n).size^2*strongNorm y :=
    (p.estimates n).strong _ hy hs
  constructor
  · have ht := ((p.small.pow 2).const_mul (projectionCost A)).mul_const (strongNorm y)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _) (fun n => ?_)
    rw [norm_sub_rev]
    exact (le_add_of_nonneg_right (mul_nonneg (p.estimates n).positive.le
      (norm_nonneg _))).trans (h n)
  · have ht := (p.small.const_mul (projectionCost A)).mul_const (strongNorm y)
    rw [mul_zero,zero_mul] at ht
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _) (fun n => ?_)
    rw [norm_sub_rev,← map_sub]
    apply le_of_mul_le_mul_left _ (p.estimates n).positive
    linarith only [h n,norm_nonneg (y-(L n).lift y)]

/-- Diffusion pairing on strong inputs. The identity for the
Laplacian uses the regularity of the test z alone. -/
theorem Refinement.diffusion_smooth (hd : TraceDensity Ω) (hz : z ∈ strong Ω)
    (hp : z ∈ free Ω) (hy : y ∈ strong Ω) (hs : y ∈ free Ω) :
    Tendsto (fun n => (L n).diffusion z y) atTop (𝓝 ⟪-laplace Ω z,y⟫) := by
  rw [← laplace_parts hd hz hy.1,real_inner_comm]
  simp_rw [Level.form]
  exact (p.project hy hs).2.inner (p.project hz hp).2

end CNSAV.Domain
