import CNSAV.Smoothing
import CNSAV.TimeTaylor

/-! Three simultaneous spatial norms on a regular time patch. The matrices
used to change norm are held fixed at the right endpoint of that patch. -/

namespace CNSAV.Paper
open Set

variable {H V E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial norms of orders zero, one and two in parabolic scaling at b. -/
structure Scaled (J : H ≃L[ℝ] V) (b : ℝ) (v : V) (C : ℝ) : Prop where
  /-- Mass norm. -/
  mass : ‖v‖ ≤ C
  /-- Gradient with the half-power weight. -/
  grad : Real.sqrt b*‖J.symm v‖ ≤ C
  /-- Positive discrete Stokes image with the full time weight. -/
  image : b*‖stokesOperator J v‖ ≤ C

/-- A bounded linear map tested in the three right-node scales. -/
def InScale (J : H ≃L[ℝ] V) (b : ℝ) (D : V →L[ℝ] E) : Prop :=
  ∀ v C, Scaled J b v C → ‖D v‖ ≤ C

variable {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u : ℝ → V}
    {C K R b s : ℝ} {v : V}

/-- The identity recovers the mass component. -/
theorem InScale.mass (J : H ≃L[ℝ] V) (b : ℝ) :
    InScale J b (ContinuousLinearMap.id ℝ V) := fun _ _ h => h.mass

/-- The scaled energy-space identification recovers the gradient. -/
theorem InScale.grad (J : H ≃L[ℝ] V) (b : ℝ) :
    InScale J b (Real.sqrt b • J.symm.toContinuousLinearMap) := by
  intro v C h
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact h.grad

/-- The scaled stiffness operator recovers the Stokes image. -/
theorem InScale.image (J : H ≃L[ℝ] V) (hb : 0 ≤ b) :
    InScale J b (b • stokesOperator J) := by
  intro v C h
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb]
  exact h.image

/-- Assemble the three components from their operator estimates. -/
theorem scaled_of_maps (hb : 0 ≤ b)
    (mass : ‖ContinuousLinearMap.id ℝ V v‖ ≤ C)
    (grad : ‖(Real.sqrt b • J.symm.toContinuousLinearMap) v‖ ≤ C)
    (image : ‖(b • stokesOperator J) v‖ ≤ C) : Scaled J b v C := by
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)] at grad
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb] at image
  exact ⟨mass,grad,image⟩

/-- Enlarge a uniform upper bound in all three norms. -/
theorem Scaled.mono {L : ℝ} (h : Scaled J b v C) (le : C ≤ L) : Scaled J b v L :=
  ⟨h.mass.trans le,h.grad.trans le,h.image.trans le⟩

private theorem shift_weight {x y s b R C : ℝ} {k : ℕ} (hk : k ≤ 2)
    (hs : 0 < s) (hb : 0 < b) (hR : 1 ≤ R) (h : b ≤ R*s)
    (hx : 0 ≤ x) (hxy : x ≤ R*y) (hy : s^k*y ≤ C) :
    x ≤ R^3*C/b^k := by
  have hr : 0 ≤ R := zero_le_one.trans hR
  have he := pow_le_pow_left₀ hb.le h k
  rw [mul_pow] at he
  rw [le_div_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left he hx
  have h₂ := mul_le_mul_of_nonneg_right hxy (show 0 ≤ R^k*s^k by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hy (show 0 ≤ R^(k+1) by positivity)
  have hc : 0 ≤ C := by
    have h₄ : 0 ≤ y := nonneg_of_mul_nonneg_right (hx.trans hxy) (by linarith : 0 < R)
    exact (by positivity : 0 ≤ s^k*y).trans hy
  have h₅ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by omega : k+1 ≤ 3)) hc
  rw [pow_succ] at h₃ h₅
  linarith only [h₁,h₂,h₃,h₅]

variable (f : Flow J B u₀ u) (prod : Flow.Products J B K) (init : ‖u₀‖^2 ≤ C)
include f prod init

/-- Weight transfer from a point of the patch to its right endpoint,
using only the ratio of positive nodes. -/
theorem Flow.scaled_derivative {k : ℕ} (hk : k ≤ 2) (hs : 0 < s) (hb : 0 < b)
    (hR : 1 ≤ R) (h : b ≤ R*s) :
    Scaled J b (iteratedDeriv k u s) (R^3*Flow.pointCap 2 K C/b^k) := by
  obtain ⟨_,m,g,a⟩ := f.pointwise prod init 2 hk hs
  rw [mul_assoc] at g a
  have hr : 0 ≤ R := zero_le_one.trans hR
  have hsqrt : Real.sqrt b ≤ R*Real.sqrt s := by
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow,Real.sq_sqrt hs.le]
    exact ⟨by positivity,h.trans (mul_le_mul_of_nonneg_right (by nlinarith) hs.le)⟩
  refine ⟨shift_weight hk hs hb hR h (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hR) m,
    shift_weight hk hs hb hR h (by positivity) ?_ g,shift_weight hk hs hb hR h (by positivity) ?_ a⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

/-- Uniform Taylor hypotheses for the solution mapped into any of the
three spatial scales on a positive patch. -/
theorem Flow.taylor {c : ℝ} (hc : 0 < c) (hb : 0 < b)
    (hR : 1 ≤ R) (h : b ≤ R*c) {D : V →L[ℝ] E} (hd : InScale J b D) :
    TaylorData (fun s => D (u s)) (fun s => D (iteratedDeriv 1 u s))
      (fun s => D (iteratedDeriv 2 u s)) c b (R^3*Flow.pointCap 2 K C) := by
  have norm (k : ℕ) (hk : k ≤ 2) s (hs : s ∈ Icc c b) :
      ‖D (iteratedDeriv k u s)‖ ≤ R^3*Flow.pointCap 2 K C/b^k :=
    hd _ _ (f.scaled_derivative prod init hk (hc.trans_le hs.1) hb hR
      (h.trans (mul_le_mul_of_nonneg_left hs.1 (zero_le_one.trans hR))))
  have der k s : HasDerivAt (fun x => D (iteratedDeriv k u x))
      (D (iteratedDeriv (k+1) u s)) s := by
    simpa using (hasDerivAt_const s D).clm_apply (f.derivative k s)
  exact ⟨fun s hs => by simpa using norm 0 (by decide) s hs,
    fun s hs => ⟨by simpa using der 0 s,by simpa using norm 1 (by decide) s hs⟩,
    fun s hs => ⟨der 1 s,norm 2 le_rfl s hs⟩⟩

end CNSAV.Paper
