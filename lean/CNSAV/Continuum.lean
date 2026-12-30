import CNSAV.ContinuousSmall
import CNSAV.SpatialComparison

/-! The continuous problem in the ambient mass space. Only the order
zero case of the weighted H² estimate for the exact solution is needed.
The mass and short-time estimates are obtained from the equation. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t a s T C h : ℝ}
variable {X : Fields W} {ε A R b : ℝ}

variable {x : W} {u : ℝ → W} {δ : ℝ}

/-- Solenoidal no-slip solution, written using the continuous inverse.
The weighted regularity is Li, Ma and Ueda (2022), Lemma 3.2, m = 0.
The data and this entire proposition are independent of any mesh. -/
structure Exact (X : Fields W) (K P : W →L[ℝ] W) (x : W) (T R : ℝ) (u : ℝ → W) : Prop where
  /-- Positive terminal time. -/
  time : 0 < T
  /-- Solenoidal datum with vanishing normal trace. -/
  datum : P x=x
  /-- Continuous Navier–Stokes equation. -/
  motion : Motion K P x T u (continuousLoad X u)
  /-- Positive-time regularity with the endpoint time weight. -/
  strong : ∀ s ∈ Ioc 0 T, u s ∈ X.reg ∧ s*X.hess (u s) ≤ R

variable (f : Exact X K P x T R u) (e : FieldEstimates X P ε C)
include f e

/-- The mass norm is bounded by the initial norm, also at the terminal
time. Positive inverse testing only requires an interior derivative. -/
theorem Exact.mass (p : Inverse K P) (ht : t ∈ Ioc 0 T) : ‖u t‖ ≤ ‖x‖ := by
  have hc := f.motion.cont.mono (Icc_subset_Icc_right ht.2)
  have hd (s) (hs : s ∈ Ioo 0 t) :
      HasDerivAt (fun r => ‖u r‖^2) (2*⟪u s,deriv u s⟫) s := by
    obtain ⟨v,hv,_⟩ := f.motion.equation s ⟨hs.1,hs.2.trans_le ht.2⟩
    rw [hv.deriv]
    exact hv.norm_sq
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope _ _ ht.1 (hc.norm.pow 2) hd
  have hs' : s ∈ Ioc 0 T := ⟨hs.1,hs.2.le.trans ht.2⟩
  obtain ⟨v,hv,he⟩ := f.motion.equation s ⟨hs.1,hs.2.trans_le ht.2⟩
  have h₁ := p.positive (v+continuousLoad X u s)
  have hr := (f.strong s hs').1
  have h₂ := e.skew _ (X.finite hr) (f.motion.range s hs') _ (X.regular hr) _ (X.regular hr)
  rw [he,inner_neg_left,inner_add_right,continuousLoad,real_inner_comm (X.adv _ _) (u s)] at h₁
  have h₃ : ⟪u s,v⟫ ≤ 0 := by linarith only [h₁,h₂]
  have h₄ := (eq_div_iff (sub_pos.mpr ht.1).ne').mp h
  rw [hv.deriv,f.motion.initial,f.datum] at h₄
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [h₄,mul_nonpos_of_nonpos_of_nonneg h₃ ht.1.le]

/-- A weighted essential supremum estimate at every positive time. -/
theorem Exact.sup (p : Inverse K P) (ht : t ∈ Ioc 0 T) :
    Real.sqrt t*X.lp 0 (u t) ≤ Real.sqrt (4*C*‖x‖*R) := by
  obtain ⟨hr,hh⟩ := f.strong t ht
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (X.grad_nonneg _))
    (Real.sqrt_nonneg t)).trans
    (Real.le_sqrt_of_sq_le (e.weighted hr ht.1 (f.mass e p ht) hh))

/-- A continuum-only choice of time for the weighted supremum norm.
Only the exact solution, the field estimates and the tolerance enter. -/
noncomputable def Exact.smallTime (f : Exact X K P x T R u) (e : FieldEstimates X P ε C)
    (hR : 0 < R) (hδ : 0 < δ) :=
  Classical.choose (continuous_small e f.time hR f.motion.cont f.strong hδ)

/-- Uniformity and smallness for the continuum-only choice of time. -/
theorem Exact.smallTime_spec (hR : 0 < R) (hδ : 0 < δ) :
    0 < f.smallTime e hR hδ ∧ ∀ s ∈ Ioc 0 T, s ≤ f.smallTime e hR hδ →
      Real.sqrt s*X.lp 0 (u s) ≤ δ := by
  obtain ⟨hp,hs⟩ := Classical.choose_spec (continuous_small e f.time hR f.motion.cont f.strong hδ)
  exact ⟨hp,fun s h hb => (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (X.grad_nonneg _)) (Real.sqrt_nonneg s)).trans (hs s h hb)⟩

end CNSAV.Spatial
