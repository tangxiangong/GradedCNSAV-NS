import CNSAV.TimeTaylor

/-! Passing derivatives to simultaneous pointwise limits using a uniform second derivative estimate on each positive-time interval. -/

namespace CNSAV.Domain
open Filter Set Metric
open scoped RealInnerProductSpace ENNReal ContDiff Topology

namespace GalerkinLimit
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Filter ℕ} [F.NeBot] {f g : ℝ → E} {u v w : ℕ → ℝ → E}
    {a t s C M : ℝ}

/-- A local quadratic remainder gives the mass-space derivative. -/
theorem derivative_of_remainder {z : E}
    (h : ∀ᶠ s in 𝓝 t, ‖f s-f t-(s-t) • z‖ ≤ C*(s-t)^2) :
    HasDerivAt f z t := by
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have ht := ((show Tendsto (fun s : ℝ => s) (𝓝[≠] t) (𝓝 t) from nhdsWithin_le_nhds).sub_const t).norm.const_mul C
  rw [sub_self,norm_zero,mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) _ ht
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs he
  have hn : s-t ≠ 0 := sub_ne_zero.mpr he
  rw [slope_def_module,← inv_smul_smul₀ hn z,← smul_sub,norm_smul,norm_inv]
  apply (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (norm_nonneg _))).trans_eq
  rw [Real.norm_eq_abs,← sq_abs (s-t)]
  field_simp

/-- Uniform second derivatives on a fixed closed positive-time interval
allow an arbitrary pointwise convergent filter for the first two jets. -/
theorem derivative_limit (ht : 0 < t)
    (h : ∀ n s, HasDerivAt (u n) (v n s) s)
    (h' : ∀ n s, HasDerivAt (v n) (w n s) s)
    (hb : ∀ n s, t/2 ≤ s → ‖w n s‖ ≤ M)
    (hu : ∀ s, 0 < s → Tendsto (fun n => u n s) F (𝓝 (f s)))
    (hv : Tendsto (fun n => v n t) F (𝓝 (g t))) : HasDerivAt f (g t) t := by
  refine derivative_of_remainder (C := M) ?_
  have hh : t ∈ Ioo (t/2) (2*t) := ⟨by linarith,by linarith⟩
  filter_upwards [isOpen_Ioo.mem_nhds hh] with s hs
  apply le_of_tendsto (((hu s ((half_pos ht).trans hs.1)).sub (hu t ht)).sub
    (hv.const_smul (s-t))).norm
  exact Eventually.of_forall fun n => Paper.taylor_difference
    (fun r _ => h n r) (fun r _ => h' n r) (fun r hr => hb n r hr.1)
    (Ioo_subset_Icc_self hh) (Ioo_subset_Icc_self hs)

end GalerkinLimit

end CNSAV.Domain
