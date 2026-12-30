import CNSAV.Reference

/-! An integrating factor for forward weighted energy estimates. The
dissipation is kept inside the bound, including the endpoint t = 0. -/

namespace CNSAV.Paper
open Set MeasureTheory

private theorem primitive_derivative {a : ℝ → ℝ} (ha : Continuous a) (t : ℝ) :
    HasDerivAt (fun x => ∫ s in (0:ℝ)..x, a s) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
    ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt

/-- For continuous energy e, loss d and nonnegative coefficient a, an
upper differential inequality on positive times bounds the energy and
all the accumulated loss. Only a right-end bound on the integral of a is used. -/
theorem integral_energy {e d a : ℝ → ℝ} {T C : ℝ} (hT : 0 ≤ T)
    (ce : Continuous e) (cd : Continuous d) (ca : Continuous a)
    (de : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt e v t ∧ v + d t ≤ a t*(1+e t))
    (hd : ∀ t ∈ Icc 0 T, 0 ≤ d t) (ha : ∀ t ∈ Icc 0 T, 0 ≤ a t)
    (he : 0 ≤ e 0) (cost : (∫ x in (0:ℝ)..T, a x) ≤ C) :
    e T + (∫ x in (0:ℝ)..T, d x) ≤ (1+e 0)*Real.exp C := by
  let D t := ∫ x in (0:ℝ)..t, d x
  let A t := ∫ x in (0:ℝ)..t, a x
  let F t := (1+e t+D t)*Real.exp (-A t)
  have dD (x) : HasDerivAt D (d x) x := primitive_derivative cd x
  have dA (x) : HasDerivAt A (a x) x := primitive_derivative ca x
  have cD : Continuous D := continuous_iff_continuousAt.mpr fun x => (dD x).continuousAt
  have cA : Continuous A := continuous_iff_continuousAt.mpr fun x => (dA x).continuousAt
  have cF : Continuous F := ((continuous_const.add ce).add cD).mul (Real.continuous_exp.comp cA.neg)
  have neg (x) (hx : x ∈ Ioo 0 T) : ∃ v, HasDerivAt F v x ∧ v ≤ 0 := by
    obtain ⟨v,hv,b⟩ := de x hx
    have hp : 0 ≤ D x := intervalIntegral.integral_nonneg hx.1.le
      (fun y hy => hd y ⟨hy.1,hy.2.trans hx.2.le⟩)
    have hh := (((hasDerivAt_const x (1:ℝ)).add hv).add (dD x)).mul (dA x).neg.exp
    refine ⟨_,hh,?_⟩
    have h := mul_nonneg (ha x (Ioo_subset_Icc_self hx)) hp
    have h' := mul_le_mul_of_nonneg_right (show v+d x ≤ a x*(1+e x+D x) by linarith only [h,b])
      (Real.exp_pos (-A x)).le
    simp only [Pi.add_apply, Pi.neg_apply]
    linarith only [h']
  have mono : AntitoneOn F (Icc 0 T) := by
    have all (x) (hx : x ∈ interior (Icc 0 T)) :
        HasDerivWithinAt F (deriv F x) (interior (Icc 0 T)) x ∧ deriv F x ≤ 0 := by
      rw [interior_Icc] at hx
      obtain ⟨v,hv,h⟩ := neg x hx
      rw [hv.deriv]
      exact ⟨hv.hasDerivWithinAt,h⟩
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cF.continuousOn
      (fun x hx => (all x hx).1) (fun x hx => (all x hx).2)
  have h := mono (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [F,D,A,intervalIntegral.integral_same,add_zero,Real.exp_zero,
    Real.exp_neg,← div_eq_mul_inv] at h
  have h₁ := (div_le_iff₀ (Real.exp_pos _)).mp h
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr cost) (by linarith : 0 ≤ 1+e 0)
  linarith only [h₁,h₂]

end CNSAV.Paper
