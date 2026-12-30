import CNSAV.CriticalSlope
import CNSAV.InteriorKernel
import CNSAV.DoubleSmoothing

/-! # Interior derivative estimates for polygon averages

Only reflected kernels supported in the polygon are tested against the
weak derivative. Zero extension serves to evaluate the integrals on the
plane and does not impose any boundary condition on the velocity.
-/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

namespace Upper
open Critical
variable {Ω : Polygon} {r s d D : ℝ} {k : Plane → ℝ} {u : Velocity Ω}
    {x : Whole Plane} {t : Plane} {f : Plane → Plane}

private theorem move_inside (a : Mollifier s k) (hu : u ∈ first Ω)
    (ht : t ∈ buffered Ω.region s) :
    jacobian (convolve k (spread Ω Plane u)) t =
      convolve k (spread Ω Tensor (grad Ω u)) t := by
  ext ⟨i,j⟩
  have hp : Partial Ω.region (axis j) (fun z => spread Ω Plane u z i)
      (fun z => spread Ω Tensor (grad Ω u) z (i,j)) :=
    (grad_partial hu i j).congr
      ((spread_ae u).symm.mono fun _ h => congrArg (fun z : Plane => z i) h)
      ((spread_ae (grad Ω u)).symm.mono fun _ h => congrArg (fun z : Tensor => z (i,j)) h)
  rw [jacobian_apply,a.toKernel.derivative,(a.toKernel.along _).component,a.toKernel.component]
  have h := hp _ (a.test_on ht)
  simp only [a.toKernel.reflection_derivative,neg_mul,integral_neg,neg_neg] at h
  exact h.symm

private theorem spread_power (G : MatrixField Ω) (hr : r ∈ Ioo (0:ℝ) 1)
    (hi : Integrable (fun z => ‖G z‖^power r) (area Ω)) :
    Integrable (fun z => ‖spread Ω Tensor G z‖^power r) ∧
    (∫ z, ‖spread Ω Tensor G z‖^power r) = ∫ z, ‖G z‖^power r ∂area Ω := by
  have hm := Ω.isOpen.measurableSet
  have hp : 0 < power r := lt_trans (by norm_num) (two_lt hr)
  have he : (fun z => ‖spread Ω Tensor G z‖^power r) =ᵐ[volume]
      Ω.region.indicator (fun z => ‖G z‖^power r) := by
    filter_upwards [spread_ae G] with z hz
    rw [hz,rep]
    by_cases h : z ∈ Ω.region
    · rw [indicator_of_mem h,indicator_of_mem h]
    rw [indicator_of_notMem h,indicator_of_notMem h,norm_zero,Real.zero_rpow hp.ne']
  refine ⟨((integrable_indicator_iff hm).mpr hi).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_indicator hm]
  rfl

/-- A polygon field of order `1+r` has an interior smoothing slope bounded
by `s^(r-1)` times its full norm, uniformly in the radius `s` and every
center whose closed smoothing disk lies in the polygon. -/
theorem polygon_slope (Ω : Polygon) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ (sobolev Ω r).high.space, ∀ s : ℝ, 0 < s →
      ∀ t ∈ buffered Ω.region s,
      ‖fderiv ℝ (convolve (scaledDensity s) (spread Ω Plane u)) t‖ ≤
        s^(r-1)*(C*(sobolev Ω r).high.size u) := by
  obtain ⟨M,hm,hM⟩ := density_bound
  obtain ⟨c,hc⟩ := region_density Ω
  have ha : 0 ≤ cost r c := Real.sqrt_nonneg _
  refine ⟨2*(M^((power r)⁻¹)*cost r c),by positivity,?_⟩
  intro u hu s hs t ht
  have a := scaled_density hs
  apply (jacobian_op _ _).trans
  rw [move_inside a hu.1 ht]
  obtain ⟨hi,he⟩ := power_integral hr hc (v := grad Ω u) hu.2
  obtain ⟨hj,eq⟩ := spread_power _ hr hi
  have hd (p : Plane) : ‖scaledDensity s p‖ ≤ s⁻¹^2*M := by
    rw [scaledDensity,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hM _) (sq_nonneg _)
  have hu' := (sobolev Ω r).high.nonneg u
  have hp : 1 ≤ power r := le_trans (by norm_num) (two_lt hr).le
  rw [show s^(r-1)*(2*(M^((power r)⁻¹)*cost r c)*(sobolev Ω r).high.size u)=
    2*(s^(r-1)*(M^((power r)⁻¹)*(cost r c*(sobolev Ω r).high.size u))) by ring]
  refine average_power a hd hp (by positivity) hj ?_ t
  rw [power_scale hr hs hm (by positivity),eq]
  refine mul_le_mul_of_nonneg_left (he.trans ?_) (by positivity)
  apply Real.rpow_le_rpow (mul_nonneg ha ((fractionalClass Tensor (area Ω) r).nonneg _))
    _ (by linarith)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg u)) ha

private theorem offset_inside (a : Mollifier s k) (hf : ContDiff ℝ ∞ f)
    (hd : ∀ p ∈ buffered Ω.region d, ‖fderiv ℝ f p‖ ≤ D)
    (hs : 0 < s) (ht : t ∈ buffered Ω.region (s+d)) :
    ‖f t-∫ p, k p • f (t-p)‖ ≤ D*s := by
  have ht' : t ∈ buffered Ω.region d := fun z hz =>
    ht z (hz.trans (le_add_of_nonneg_left hs.le))
  have hi : Integrable (fun p => k p • f (t-p)) :=
    a.compact.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      a.smooth.continuous hf.continuous.locallyIntegrable t
  have h₀ : 0 ≤ D := (norm_nonneg _).trans (hd t ht')
  have hj := a.integrable.smul_const (f t)
  have he : f t-∫ p, k p • f (t-p) = ∫ p, k p • f t-k p • f (t-p) := by
    rw [integral_sub hj hi,integral_smul_const,a.unit,one_smul]
  rw [he]
  have hw : (∫ p, ‖k p‖)=1 := a.weight_one
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (hj.sub hi).norm (a.integrable.norm.mul_const (D*s)) ?_).trans_eq
    (by rw [integral_mul_const,hw,one_mul]))
  intro p
  simp only [Pi.sub_apply,← smul_sub,norm_smul]
  by_cases h : k p=0
  · simp [h]
  have hp : t-p ∈ buffered Ω.region d := by
    intro z hz
    rw [sub_sub]
    exact ht _ ((norm_add_le p z).trans (add_le_add (a.radius p h) hz))
  have hu := (buffered_convex Ω.convex d).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => hf.differentiable (by simp) p) hd hp ht'
  rw [sub_sub_cancel] at hu
  exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left (a.radius p h) h₀))
    (norm_nonneg _)

/-- Comparing two averages of a whole-plane mass field at the same
interior center needs slope bounds only on admissible centers. The
support of the iterated average has radius at most `s + s*q`. -/
theorem polygon_step {q : ℝ} (hq : 0 < q) (hs : 0 < s)
    (h : ∀ d : ℝ, 0 < d → ∀ t ∈ buffered Ω.region d,
      ‖fderiv ℝ (convolve (scaledDensity d) x) t‖ ≤ d^(r-1)*D)
    (ht : t ∈ buffered Ω.region (s+s*q)) :
    ‖convolve (scaledDensity (s*q)) x t-convolve (scaledDensity s) x t‖ ≤
      (q^(r-1)+q)*D*s^r := by
  have hu := mul_pos hs hq
  have a := scaled_density hs
  have b := scaled_density hu
  have h₁ := offset_inside a (b.smoothing x) (h _ hu) hs ht
  have h₂ := offset_inside b (a.smoothing x) (h _ hs) hu
    (show t ∈ buffered Ω.region (s*q+s) by rwa [add_comm])
  rw [a.toKernel.interchange b.toKernel] at h₁
  rw [norm_sub_rev] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [Real.mul_rpow hs.le hq.le,Real.rpow_sub_one hs.ne']
  field_simp

end Upper
end CNSAV.Domain
