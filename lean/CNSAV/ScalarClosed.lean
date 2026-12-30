import CNSAV.PhysicalStream
import CNSAV.PlaneMass

/-! Closedness in mass of the weak derivative on the polygon, including the homogeneous trace condition. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {z : Scalar Ω} {φ : Plane → ℝ}

/-- A compactly supported scalar test on the whole plane defines
a continuous mass functional, even when its support meets the boundary. -/
theorem test_continuous (h : Continuous φ) (hc : HasCompactSupport φ) :
    Continuous (fun q : Scalar Ω => ∫ x, φ x*rep q x) := by
  have hm : MemLp φ 2 volume := h.memLp_of_hasCompactSupport hc
  have he : (fun q : Scalar Ω => ∫ x, φ x*rep q x)=
      fun q => ⟪hm.toLp φ,spread Ω ℝ q⟫ := by
    funext q
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp,spread_ae q] with x hx hy
    rw [hx,hy]
    simp [mul_comm]
  rw [he]
  exact continuous_const.inner (spread Ω ℝ).continuous

/-- Pass to an L² limit on each side of the weak derivative
identity. The test domain is fixed throughout the sequence. -/
theorem Diff.limit {p r : ℕ → Scalar Ω} (a : ∀ n, Diff b j (p n) (r n))
    (hp : Tendsto p atTop (𝓝 q)) (hr : Tendsto r atTop (𝓝 z)) : Diff b j q z := by
  intro φ hφ
  have hd : Continuous (fun x => fderiv ℝ φ x (axis j)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have l := (test_continuous hφ.1.continuous hφ.2.1).continuousAt.tendsto.comp hr
  have d := (test_continuous hd (hφ.2.1.fderiv_apply ℝ _)).continuousAt.tendsto.comp hp
  exact tendsto_nhds_unique l (d.neg.congr fun n => (a n φ hφ).symm)

/-- Closed scalar gradient in the product of two mass spaces. -/
theorem ScalarGrad.limit {p : ℕ → Scalar Ω} {v : ℕ → Velocity Ω}
    (h : ∀ n, ScalarGrad b (p n) (v n))
    (hp : Tendsto p atTop (𝓝 q)) (hv : Tendsto v atTop (𝓝 u)) :
    ScalarGrad b q u :=
  fun i => Diff.limit (fun n => h n i) hp (coord_limit i hv)

/-- The Dirichlet Poincaré bound for scalar functions follows
already by testing the weak Poisson problem with the input. -/
theorem DirichletPoisson.poincare {C : ℝ} (a : DirichletPoisson Ω C)
    (hq : q ∈ scalarFirst Ω true) : ‖q‖ ≤ C*‖gradQ Ω q‖ := by
  obtain ⟨p,_,he,h⟩ := a q
  have hg : ‖gradQ Ω p‖ ≤ C*‖q‖ := by
    unfold secondNorm firstNorm at h
    linarith only [h,norm_nonneg p,norm_nonneg (grad Ω (gradQ Ω p))]
  have hh := (real_inner_le_norm (gradQ Ω p) (gradQ Ω q)).trans
    (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  rw [he q hq,real_inner_self_eq_norm_sq] at hh
  rcases (norm_nonneg q).eq_or_lt with h₀|h₀
  · have hq₀ := norm_eq_zero.mp h₀.symm
    simp [hq₀]
  exact le_of_mul_le_mul_left (by linarith only [hh]) h₀

end CNSAV.Domain
