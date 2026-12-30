import CNSAV.ProjectionLimit

/-! Uniform control of diffusion tested against one projected smooth field, as a functional on L². -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
open Paper
variable {e : Element} {l : Level Ω A e} {L : ℕ → Level Ω A e}

/-- Move the discrete Stokes operator onto the fixed test. -/
noncomputable def Level.diffusionTest (l : Level Ω A e) (z : Velocity Ω) :
    Velocity Ω →L[ℝ] ℝ :=
  (innerSL ℝ (stokesOperator l.space.identify (l.projectTo z))).comp (l.projectTo)

/-- The mass functional gives exactly the projected diffusion form. -/
theorem Level.diffusionTest_eq (l : Level Ω A e) (z x : Velocity Ω) :
    l.diffusionTest z x=l.diffusion z x := by
  rw [Level.diffusion,stokesOperator_symmetric,real_inner_comm]
  rfl

/-- Uniform norm bound supplied by the projected Stokes estimate. -/
theorem Level.Estimates.diffusionTest_bound (h : l.Estimates)
    (hz : z ∈ Domain.strong Ω) (hp : z ∈ free Ω) :
    ‖l.diffusionTest z‖ ≤ imageCost A*strongNorm z := by
  have hc := (norm_nonneg _).trans (h.image z hz hp)
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  rw [l.diffusionTest_eq,Level.diffusion,stokesOperator_symmetric,mul_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (l.contraction x) (h.image _ hz hp) (norm_nonneg _) (norm_nonneg _))

/-- The discrete diffusion terms converge uniformly on any compact
set of solenoidal inputs by the common bound on the strong test. -/
theorem Refinement.compact_diffusion (p : Refinement L)
    (d : TestDense (helm Ω) (core Ω Plane)) (hd : TraceDensity Ω)
    (hz : z ∈ strong Ω) (hp : z ∈ free Ω) {S : Set (Velocity Ω)}
    (hs : IsCompact S) (hf : S ⊆ free Ω) :
    TendstoUniformlyOn (fun i y => (L i).diffusion z y) (fun y => ⟪-laplace Ω z,y⟫) atTop S := by
  have hb := fun i => (p.estimates i).diffusionTest_bound hz hp
  simp_rw [← Level.diffusionTest_eq]
  apply compact_convergence hb hs
  intro x hx
  apply closed_convergence (B := innerSL ℝ (-laplace Ω z)) hb _ (closure_free d (hf hx))
  intro y hy
  simp_rw [Level.diffusionTest_eq]
  exact p.diffusion_smooth hd hz hp (core_strong Ω hy.1) hy.2

end CNSAV.Domain
