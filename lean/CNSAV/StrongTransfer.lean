import CNSAV.SplitEvolution

/-! An operator estimate from the two strong time integrals with opposite derivative placements. -/

namespace CNSAV.Spatial
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {K L P Q : W →L[ℝ] W} {t s a b C h : ℝ}
variable (u : Heat K P) (p : Inverse K P)

variable (v : Heat L Q) {X : Fields W}

omit [CompleteSpace W] in
private theorem product_norm {A B : W →L[ℝ] W} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b)
    (D : W →L[ℝ] W) (x : W) :
    ‖A (D (B x))‖ ≤ (a*b)*(‖D‖*‖x‖) := by
  have ha := (norm_nonneg A).trans hA
  calc
    _ ≤ a*‖D (B x)‖ := (A.le_opNorm _).trans (by gcongr)
    _ ≤ a*(‖D‖*‖B x‖) := by gcongr; exact D.le_opNorm _
    _ ≤ a*(‖D‖*(b*‖x‖)) := by
      gcongr
      exact (B.le_opNorm x).trans (by gcongr)
    _ = _ := by ring

omit [CompleteSpace W] in
private theorem half_integral {F : ℝ → W} {M : ℝ} (ht : 0 < t) (width : b-a=t/2)
    (hf : ∀ s ∈ Icc a b, ‖F s‖ ≤ (16/t^2)*M) :
    ‖∫ s in a..b, F s‖ ≤ 8/t*M := by
  have hab : a ≤ b := by linarith
  have hb : ∀ s ∈ uIoc a b, ‖F s‖ ≤ (16/t^2)*M := by
    rw [uIoc_of_le hab]
    exact fun s hs => hf _ (Ioc_subset_Icc_self hs)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans_eq
  rw [width,abs_of_pos (half_pos ht)]
  field_simp
  ring

private theorem second_bound (m : Conforming X K P) (ht : 0 < t) (hs : t/2 ≤ s) :
    ‖deriv (deriv u.E) s‖ ≤ 16/t^2 := by
  apply (m.operator_bounds u ((half_pos ht).trans_le hs)).2.2.trans
  calc
    _ ≤ 4/(t/2)^2 := by gcongr
    _ = _ := by field_simp; ring

/-- Estimate both integrals uniformly on their respective half intervals.
The upper bound involves only the stationary inverse difference and time. -/
theorem split_integral_bounds (m : Conforming X K P) (n : Conforming X L Q)
    (ht : 0 < t) (x : W) :
    ‖∫ s in (0:ℝ)..(t/2), deriv (deriv v.E) (t-s) ((K-L) (u.E s x))‖ ≤
      8/t*(‖K-L‖*‖x‖) ∧
    ‖∫ s in (t/2)..t, v.E (t-s) ((K-L) (deriv (deriv u.E) s x))‖ ≤
      8/t*(‖K-L‖*‖x‖) := by
  constructor
  · apply half_integral ht (by ring)
    intro s hs
    have hm : ‖u.E s‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => by rw [one_mul]; exact u.mass m.inverse x hs.1)
    simpa only [mul_one] using product_norm (second_bound v n ht
      (show t/2 ≤ t-s by linarith [hs.2])) hm (K-L) x
  · apply half_integral ht (by ring)
    intro s hs
    have hn : ‖v.E (t-s)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun x => by rw [one_mul]; exact v.mass n.inverse x (sub_nonneg.mpr hs.2))
    simpa only [one_mul] using product_norm hn (second_bound u m ht hs.1) (K-L) x

/-- The strong integral proof gives 1+1 for the endpoints, 2+2
for the two midpoint terms and 8+8 for the two integrals. -/
theorem split_difference (m : Conforming X K P) (n : Conforming X L Q)
    (ht : 0 < t) : ‖u.E t-v.E t‖ ≤ min 2 (22*‖K-L‖/t) := by
  apply le_min
  · have ha := (m.operator_bounds u ht).1
    have hb := (n.operator_bounds v ht).1
    exact (norm_sub_le _ _).trans (by linarith)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hi : ‖ContinuousLinearMap.id ℝ W‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have h₁ := product_norm hi (m.operator_bounds u ht).2.1 (K-L) x
  have h₂ := product_norm (n.operator_bounds v ht).2.1 hi (K-L) x
  obtain ⟨hm,hd,_⟩ := m.operator_bounds u (half_pos ht)
  obtain ⟨hn,he,_⟩ := n.operator_bounds v (half_pos ht)
  have h₃ := product_norm he hm (K-L) x
  have h₄ := product_norm hn hd (K-L) x
  simp only [ContinuousLinearMap.id_apply,one_mul,mul_one,show 1/(t/2)=2/t by ring] at h₁ h₂ h₃ h₄
  obtain ⟨hl,hr⟩ := split_integral_bounds u v m n ht x
  rw [split_evolution u m.inverse v n.inverse ht x]
  have combine {y z : W} {A B : ℝ} (h : ‖y‖ ≤ A) (k : ‖z‖ ≤ B) : ‖y+z‖ ≤ A+B :=
    (norm_add_le y z).trans (add_le_add h k)
  have endpoints := (norm_sub_le _ _).trans (add_le_add ((norm_neg _).le.trans h₁) h₂)
  have boundary := combine (combine endpoints h₃) h₄
  exact (combine (combine boundary hl) hr).trans_eq (by ring)

/-- Transfer a stationary spatial estimate in the common mass space.
This bound holds at every positive time with no restriction on the
relation between the two projected spaces. -/
theorem split_rate (m : Conforming X K P) (n : Conforming X L Q)
    (ht : 0 < t) (stationary : ‖K-L‖ ≤ C*h^2) :
    ‖u.E t-v.E t‖ ≤ min 2 (22*C*h^2/t) := by
  apply (split_difference u v m n ht).trans
  rw [mul_assoc (22:ℝ) C]
  gcongr

end CNSAV.Spatial
