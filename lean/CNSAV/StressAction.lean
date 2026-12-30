import CNSAV.StressError
import CNSAV.DualSemigroup

/-! Distributional divergence of the actual stress difference after evolution, and ordinary force estimates. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r s ε t : ℝ} {D K : Velocity Ω →L[ℝ] Velocity Ω}
    {hs : strong Ω ≤ bounded Ω}
variable {A R C : ℝ}

/-- The pointwise stress is paired with a negative gradient. Both
integrations by parts use only solenoidality and zero normal trace of
the advectors, including the RT-projected one. -/
theorem stress_integral (hd : TraceDensity Ω) (d : Flux (fields hs) (helm Ω) D)
    (hu : u ∈ strong Ω) (hp : helm Ω u=u) (hv : v ∈ dir Ω) (hw : w ∈ dir Ω) :
    ⟪advect Ω u u-advect Ω (D v) v,w⟫=∫ a, ⟪stress D u v a,(-grad Ω w) a⟫ ∂area Ω := by
  rw [inner_sub_left,skew hd _ (hs hu) hp _ hu.1 _ hw,
    skew hd _ (d.bounded v) (d.solenoidal v) _ hv _ hw,neg_sub_neg,
    L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner (𝕜 := ℝ) _ _)
      (L2.integrable_inner (𝕜 := ℝ) _ _)]
  apply integral_congr_ae
  filter_upwards [advect_ae (hs hu) w,advect_ae (show D v ∈ bounded Ω from d.bounded v) w,
    Lp.coeFn_neg (grad Ω w)] with a hx hy hn
  rw [hx,hy,hn,Pi.neg_apply,stress,inner_neg_right,inner_sub_left,outer_inner,outer_inner,
    neg_sub]

/-- The evolved difference of strong loads represents exactly the
evolved row divergence of the weak tensor difference. -/
theorem stress_action (hd : TraceDensity Ω) (d : Flux (fields hs) (helm Ω) D)
    (hu : u ∈ strong Ω) (hp : helm Ω u=u) (hv : v ∈ dir Ω)
    (p : ContinuousStokes (fields hs) K (helm Ω) C)
    (a : Heat K (helm Ω)) (ht : 0 < t) :
    DualAction (divergenceTest (a.E t)) (stress D u v)
      (a.E t (advect Ω u u-advect Ω (D v) v)) := by
  intro x
  rw [a.symmetric p.inverse ht]
  apply stress_integral hd d hu hp hv
  have h := p.conforming.domain (-a.first t x)
  rwa [a.lift x ht] at h

/-- The discrete load bound with the singular power s^(ε/2-1).
All constants here come from separate weighted solution estimates. -/
theorem force_weighted (d : Flux (fields hs) (helm Ω) D)
    (he : ε ∈ Ioo (0:ℝ) 1) (ht : 0 < t)
    (m : PairAt (fields hs) (helm Ω) D R t u v) :
    MemLp (advect Ω (D v) v) (index (1+ε)) (area Ω) ∧
    normAt (1+ε) (advect Ω (D v) v) ≤ R^2*t^(ε/2-1) := by
  have hR := (norm_nonneg _).trans m.second
  have h₁ : D v ∈ bounded Ω := d.bounded v
  obtain ⟨hm,h⟩ := force_norm he.1.le h₁ v
  have h₂ := lp_power (ε := 1-ε) (z := normAt ε (D v)) ht (sub_pos.mpr he.2)
    (sub_lt_self _ he.1) (norm_nonneg _) (normAt_nonneg 0 (D v))
    ((d.mass _).trans m.second) (show Real.sqrt t*normAt 0 (D v) ≤ R from m.projected)
    (by rw [sub_sub_cancel]; exact normAt_interpolate h₁ he)
  rw [sub_sub_cancel,mul_comm (R^ε),complementary hR] at h₂
  rw [pow_two]
  exact ⟨hm,h.trans (force_power ht (norm_nonneg _) h₂ m.gradient hR)⟩

/-- The weighted stress bound with the coefficient used in the
singular nonlinear integral, retaining the RT consistency term. -/
theorem stress_weighted (d : Flux (fields hs) (helm Ω) D)
    (he : ε ∈ Ioo (0:ℝ) 1) (ht : 0 < t)
    (m : PairAt (fields hs) (helm Ω) D R t u v) :
    MemLp (stress D u v) (index (2-ε)) (area Ω) ∧
    (eLpNorm (stress D u v) (index (2-ε)) (area Ω)).toReal ≤
      t^(-(ε/2))*coefficient (fields hs) D ε t u v*(‖u-v‖+‖u-D u‖) := by
  rw [coefficient,← mul_assoc,← Real.rpow_add ht,neg_add_cancel,Real.rpow_zero,one_mul]
  exact stress_bound d (Ioo_subset_Icc_self he) (hs m.reg) v

end CNSAV.Domain
