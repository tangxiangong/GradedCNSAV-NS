import CNSAV.PolygonSlope
import CNSAV.MorreyBound

/-! # The unrestricted polygon embedding of order 1 + r

At a fine scale the averaging center may be arbitrarily close to the
boundary. Move it towards the center of an inscribed disk before comparing
consecutive scales. The motion and the comparison both cost a constant times
the radius to the power `r`, so the estimates sum uniformly over all scales.
-/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

namespace Upper
variable {Ω : Polygon} {r s d D q : ℝ} {x : Whole Plane} {t : Plane}

private theorem move_center (B : Radii Ω) (hs : 0 < s) (ha : s ≤ B.a/8)
    (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ buffered Ω.region (s*q)) :
    ∃ y ∈ buffered Ω.region (s+s*q), ‖t-y‖ ≤ 2*B.b/B.a*s := by
  have hp := B.pos
  have ht' : t ∈ Ω.region := by
    simpa using ht 0 (by rw [norm_zero]; exact (mul_pos hs hq.1).le)
  let d := 2*s/B.a
  have hd : d ∈ Ioo (0:ℝ) (1/2) :=
    ⟨by unfold d; positivity,(div_lt_iff₀ hp).mpr (by linarith)⟩
  refine ⟨B.shrink d t,?_,?_⟩
  · intro z hz
    rw [sub_eq_add_neg]
    apply B.support hd (subset_closure ht')
    rw [norm_neg,show B.a*d=2*s by unfold d; field_simp]
    linarith only [hz,mul_lt_mul_of_pos_left hq.2 hs]
  rw [norm_sub_rev,show B.shrink d t-t=d • (B.center-t) by unfold Radii.shrink; module,
    norm_smul,Real.norm_of_nonneg hd.1.le,← dist_eq_norm,dist_comm]
  exact (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp (B.outside ht')).le hd.1.le).trans_eq
    (by unfold d; ring)

private theorem move_step (B : Radii Ω) (hs : 0 < s) (ha : s ≤ B.a/8)
    (hq : q ∈ Ioo (0:ℝ) 1) (hD : 0 ≤ D)
    (h : ∀ d : ℝ, 0 < d → ∀ t ∈ buffered Ω.region d,
      ‖fderiv ℝ (convolve (scaledDensity d) x) t‖ ≤ d^(r-1)*D)
    (ht : t ∈ buffered Ω.region (s*q)) :
    ∃ y ∈ buffered Ω.region s,
    ‖convolve (scaledDensity (s*q)) x t-convolve (scaledDensity s) x y‖ ≤
      (q^(r-1)*(2*B.b/B.a)+q^(r-1)+q)*D*s^r := by
  obtain ⟨y,hy,hm⟩ := move_center B hs ha hq ht
  have hp := mul_pos hs hq.1
  have hy' : y ∈ buffered Ω.region (s*q) :=
    fun z hz => hy z (hz.trans (le_add_of_nonneg_left hs.le))
  refine ⟨y,fun z hz => hy z (hz.trans (le_add_of_nonneg_right hp.le)),?_⟩
  have hu := (buffered_convex Ω.convex (s*q)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => ((scaled_density hp).smoothing x).differentiable (by simp) z)
    (h _ hp) hy' ht
  have hv := hu.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hv (polygon_step hq.1 hs h hy)).trans_eq ?_)
  rw [Real.mul_rpow hs.le hq.1.le,Real.rpow_sub_one hs.ne']
  field_simp
  ring

private theorem polygon_series (B : Radii Ω) (hr : 0 < r) (hs : 0 < s) (ha : s ≤ B.a/8)
    (hq : q ∈ Ioo (0:ℝ) 1) (hD : 0 ≤ D)
    (h : ∀ d : ℝ, 0 < d → ∀ t ∈ buffered Ω.region d,
      ‖fderiv ℝ (convolve (scaledDensity d) x) t‖ ≤ d^(r-1)*D)
    {M : ℝ} (hM : ∀ t, ‖convolve (scaledDensity s) x t‖ ≤ M)
    (n : ℕ) (ht : t ∈ buffered Ω.region (s*q^n)) :
    ‖convolve (scaledDensity (s*q^n)) x t‖ ≤
    M+((q^(r-1)*(2*B.b/B.a)+q^(r-1)+q)/(1-q^r))*D*s^r := by
  let L := (q^(r-1)*(2*B.b/B.a)+q^(r-1)+q)/(1-q^r)
  have hp := hq.1
  have ht' := sub_pos.mpr (Real.rpow_lt_one hp.le hq.2 hr)
  have hb := B.outer
  have ha' := B.pos
  have hl : 0 ≤ L := div_nonneg (by positivity) ht'.le
  have he : L*(1-q^r) = q^(r-1)*(2*B.b/B.a)+q^(r-1)+q :=
    div_mul_cancel₀ _ ht'.ne'
  have hi (m : ℕ) (z : Plane) (hz : z ∈ buffered Ω.region (s*q^m)) :
      ‖convolve (scaledDensity (s*q^m)) x z‖ + L*D*(s*q^m)^r ≤ M+L*D*s^r := by
    induction m generalizing z with
    | zero =>
      rw [pow_zero,mul_one]
      exact add_le_add (hM z) le_rfl
    | succ m ih =>
      rw [pow_succ,← mul_assoc] at hz ⊢
      have hm : s*q^m ≤ B.a/8 :=
        (mul_le_of_le_one_right hs.le (pow_le_one₀ hp.le hq.2.le)).trans ha
      obtain ⟨y,hy,hy'⟩ := move_step B (by positivity) hm hq hD h hz
      have hh := (norm_sub_norm_le _ _).trans hy'
      rw [← he] at hh
      rw [Real.mul_rpow (by positivity : 0 ≤ s*q^m) hp.le]
      linarith only [ih y hy,hh]
  exact (le_add_of_nonneg_right (by positivity)).trans (hi n t ht)

end Upper

/-- The unrestricted polygon space of order `1+r` embeds in the essential
supremum space for every `0 < r < 1`. The constant depends only on the
polygon and the exponent. No trace or divergence condition is imposed. -/
theorem polygon_high_embedding (Ω : Polygon) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ (sobolev Ω r).high.space,
      u ∈ bounded Ω ∧ normAt 0 u ≤ C*(sobolev Ω r).high.size u := by
  obtain ⟨B⟩ := Ω.radii
  obtain ⟨M,hm,hM⟩ := density_fourth
  obtain ⟨C,hc,h⟩ := Upper.polygon_slope Ω hr
  let q : ℝ := (1/2)^2
  have hq : q ∈ Ioo (0:ℝ) 1 := by unfold q; norm_num
  have hp := hq.1
  have ha := B.pos
  have hb := B.outer
  let s := Real.sqrt (B.a/8)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s^2 ≤ B.a/8 := (Real.sq_sqrt (by positivity)).le
  let L := (q^(r-1)*(2*B.b/B.a)+q^(r-1)+q)/(1-q^r)
  have hl : 0 ≤ L := div_nonneg (by positivity)
    (sub_pos.mpr (Real.rpow_lt_one hp.le hq.2 hr.1)).le
  have hm' := zero_lt_one.trans_le hm
  refine ⟨(M/s)^2+L*C*(s^2)^r,by positivity,?_⟩
  intro u hu
  have hn := (sobolev Ω r).high.nonneg u
  let X := spread Ω Plane u
  obtain ⟨σ,hσ,hg⟩ := smooth_subsequence hs X
  have ht : Tendsto (fun n : ℕ => s^2*q^(σ n)) atTop (𝓝[>] 0) := by
    have ht₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hq.2).comp hσ.tendsto_atTop
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht₀.const_mul (s^2),
      Eventually.of_forall (fun _ => mul_pos (sq_pos_of_pos hs) (pow_pos hp _))⟩
  apply sup_bound (by positivity)
  filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem Ω.isOpen.measurableSet,
    ae_restrict_of_ae (spread_ae u),rep_ae u] with t ht₁ ht₂ ht₃ ht₄
  rw [← ht₄,← ht₃]
  apply le_of_tendsto ht₁.norm
  filter_upwards [ht.eventually (buffered_eventually Ω.isOpen ht₂)] with n hn'
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  have hu' := Upper.polygon_series B hr.1 (sq_pos_of_pos hs) hs' hq (mul_nonneg hc hn)
    (h u hu) (smoothed_value hM hs X) (σ n) hn'
  rw [LinearIsometry.norm_map] at hu'
  refine hu'.trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (high_mass r u) (sq_nonneg _))
    (le_of_eq (by ring))

end CNSAV.Domain
