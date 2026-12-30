import CNSAV.FieldNorms

/-! Uniform initial smallness for the continuous solution. The comparison
field may be chosen to be a single positive-time value. Thus no modulus
of regularity at zero other than continuity in mass is required. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t a s T C h : ℝ}
variable {X : Fields W} {ε A R b : ℝ}
variable {u : ℝ → W} {δ : ℝ}

/-- Sum of the uniform and Dirichlet norms of a strong field. -/
noncomputable def strength (X : Fields W) (x : W) := X.lp 0 x+X.grad x

/-- Interpolation for the sum, followed by multiplication by time. -/
theorem FieldEstimates.weighted (e : FieldEstimates X P ε C) {x : W} (hx : x ∈ X.reg)
    (ht : 0 < t) (h₁ : ‖x‖ ≤ A) (h₂ : t*X.hess x ≤ R) :
    (Real.sqrt t*strength X x)^2 ≤ 4*C*A*R := by
  have hc := zero_le_one.trans e.one
  have ha := (norm_nonneg _).trans h₁
  have hm := mul_le_mul h₁ h₂ (mul_nonneg ht.le (X.hess_nonneg _)) ha
  have h₃ := mul_le_mul_of_nonneg_left (e.agmon x hx) ht.le
  have h₄ := mul_le_mul_of_nonneg_left (e.first x hx) ht.le
  rw [mul_pow,Real.sq_sqrt ht.le,strength]
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_left hm hc,
    mul_nonneg ht.le (sq_nonneg (X.lp 0 x-X.grad x))]

/-- Initial smallness of the continuous velocity and gradient. The
split time depends only on the fixed curve and its continuum bounds. -/
theorem continuous_small (e : FieldEstimates X P ε C)
    (hT : 0 < T) (hR : 0 < R) (hc : ContinuousOn u (Icc 0 T))
    (reg : ∀ s ∈ Ioc 0 T, u s ∈ X.reg ∧ s*X.hess (u s) ≤ R) (hd : 0 < δ) :
    ∃ b, 0 < b ∧ ∀ s ∈ Ioc 0 T, s ≤ b → Real.sqrt s*strength X (u s) ≤ δ := by
  have hC := zero_lt_one.trans_le e.one
  let ρ := (δ/2)^2/(16*C*R)
  have hp : 0 < ρ := by unfold ρ; positivity
  obtain ⟨d,h₁,h₂⟩ := Metric.continuousWithinAt_iff.mp (hc 0 (left_mem_Icc.mpr hT.le)) ρ hp
  let a := min T (d/2)
  have ha : 0 < a := lt_min hT (half_pos h₁)
  have ha' : a ≤ T := min_le_left _ _
  have hused (s : ℝ) (hs : s ∈ Ioc 0 T) (h : s ≤ a) : ‖u s-u 0‖ ≤ ρ := by
    rw [← dist_eq_norm]
    apply (h₂ (Ioc_subset_Icc_self hs) _).le
    rw [Real.dist_eq,sub_zero,abs_of_pos hs.1]
    exact (h.trans (min_le_right _ _)).trans_lt (half_lt_self h₁)
  let M := strength X (u a)
  have hM : 0 ≤ M := add_nonneg (X.lp_nonneg _ _) (X.grad_nonneg _)
  let B := δ/2/(1+M)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min a (B^2),lt_min ha (sq_pos_of_pos hB),?_⟩
  intro s hs hb
  obtain ⟨hle,hsq⟩ := le_min_iff.mp hb
  have hw : Real.sqrt s*M ≤ δ/2 := by
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hB.le] at h
    exact (mul_le_mul h (le_add_of_nonneg_left zero_le_one) hM hB.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have hma : ‖u s-u a‖ ≤ 2*ρ :=
    (norm_sub_le_norm_sub_add_norm_sub (u s) (u 0) (u a)).trans (by
      rw [norm_sub_rev (u 0) (u a),two_mul]
      exact add_le_add (hused s hs hle) (hused a ⟨ha,ha'⟩ le_rfl))
  obtain ⟨hs',hsa⟩ := reg s hs
  obtain ⟨hu,hua⟩ := reg a ⟨ha,ha'⟩
  have hha : s*X.hess (u s-u a) ≤ 2*R := by
    apply (mul_le_mul_of_nonneg_left (X.hess_sub _ hs' _ hu) hs.1.le).trans
    linarith only [hsa,hua,mul_le_mul_of_nonneg_right hle (X.hess_nonneg (u a))]
  have he := e.weighted (X.reg.sub_mem hs' hu) hs.1 hma hha
  have hδ : Real.sqrt s*strength X (u s-u a) ≤ δ/2 := by
    apply le_trans (le_abs_self _)
    apply (sq_le_sq₀ (abs_nonneg _) (half_pos hd).le).mp
    rw [sq_abs]
    exact he.trans_eq (by unfold ρ; field_simp; ring)
  have h₃ := X.sup_add _ (X.finite (X.reg.sub_mem hs' hu)) _ (X.finite hu)
  have h₄ := X.grad_add _ (X.regular (X.reg.sub_mem hs' hu)) _ (X.regular hu)
  rw [sub_add_cancel] at h₃ h₄
  unfold M strength at *
  linarith only [hw,hδ,mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (Real.sqrt_nonneg s)]

end CNSAV.Spatial
