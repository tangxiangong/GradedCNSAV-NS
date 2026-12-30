import CNSAV.MassHolder

/-! Continuity of the finite Lebesgue norms away from the initial time, using only weighted supremum bounds. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u : ℝ → Velocity Ω} {T s ε R : ℝ}

/-- Reverse triangle inequality with finiteness supplied by the
boundedness of the two velocities. -/
theorem normAt_reverse {v w : Velocity Ω} (hv : v ∈ finiteAt Ω Plane 0)
    (hw : w ∈ finiteAt Ω Plane 0) (he : ε ≤ 1) :
    |normAt ε v-normAt ε w| ≤ normAt ε (v-w) := by
  have h := finite_of_sup ((finiteAt Ω Plane 0).sub_mem hv hw) ε
  have h₁ := normAt_add he h (finite_of_sup hw ε)
  have h₂ := normAt_sub he (finite_of_sup hv ε) h
  rw [sub_add_cancel] at h₁
  rw [sub_sub_cancel] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Strong continuity in L² and the square-root time bound in L∞
give continuity of every intervening norm on the positive interval. -/
theorem normAt_on (hu : ContinuousOn u (Ioo 0 T))
    (hb : ∀ t ∈ Ioo 0 T, u t ∈ finiteAt Ω Plane 0 ∧ Real.sqrt t*normAt 0 (u t) ≤ R)
    (he : ε ∈ Ioo (0:ℝ) 1) :
    ContinuousOn (fun t => normAt ε (u t)) (Ioo 0 T) := by
  intro s hs
  have hv := hb s hs
  have hp := hs.1
  let M t := R/Real.sqrt t+normAt 0 (u s)
  have hm : ContinuousAt M s := by unfold M; fun_prop (disch := positivity)
  have hc : ContinuousWithinAt (fun r => ‖u r-u s‖^ε*(M r)^(1-ε)) (Ioo 0 T) s :=
    (((hu s hs).sub continuousWithinAt_const).norm.rpow_const (Or.inr he.1.le)).mul
      (hm.continuousWithinAt.rpow_const (Or.inr (sub_nonneg.mpr he.2.le)))
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun r => ‖u r-u s‖^ε*(M r)^(1-ε)) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' := hb t ht
    rw [Real.norm_eq_abs]
    apply (normAt_reverse ht'.1 hv.1 he.2.le).trans
    have h := (finiteAt Ω Plane 0).sub_mem ht'.1 hv.1
    apply (normAt_interpolate h he).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow (normAt_nonneg _ _) _ (sub_nonneg.mpr he.2.le)
    apply (normAt_sub zero_le_one ht'.1 hv.1).trans
    refine add_le_add ?_ le_rfl
    rw [le_div_iff₀ (Real.sqrt_pos.mpr ht.1),mul_comm]
    exact ht'.2
  · simpa only [sub_self,norm_zero,Real.zero_rpow he.1.ne',zero_mul] using hc.tendsto

end CNSAV.Domain
