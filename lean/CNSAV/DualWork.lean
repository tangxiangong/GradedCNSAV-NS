import CNSAV.DualPath

/-! Restriction, subtraction, and integration of the time derivative in the strong dual. -/

namespace CNSAV.Domain
open Spatial MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Energy
variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T t s δ : ℝ} {n : ℕ}
variable {J : V →L[ℝ] H} {f g : ℝ → H} {v w : ℝ → V}
    {d e : ℝ → V →L[ℝ] ℝ}

variable (p : Path J T f v d)
include p

/-- Restrict a path and both Bochner fields to an earlier observation time. -/
theorem Path.restrict (ht : t ≤ T) : Path J t f v d := by
  have h := Ioc_subset_Ioc_right (a := (0:ℝ)) ht
  have hm := Measure.restrict_mono_set volume h
  exact ⟨p.continuous.mono (Icc_subset_Icc_right ht),
    fun _ hs => p.constraint _ (Icc_subset_Icc_right ht hs),p.state.mono_measure hm,
    ae_restrict_of_ae_restrict_of_subset h p.represents,p.derivative.mono_measure hm,
    fun _ hs => p.primitive _ (Icc_subset_Icc_right ht hs)⟩

/-- The derivative is integrable over each initial interval. -/
theorem Path.integrable (ht : t ≤ T) : IntegrableOn d (Ioc 0 t) :=
  (p.restrict ht).derivative.integrable (by norm_num)

/-- The difference has the difference of the weak derivatives. -/
theorem Path.sub (q : Path J T g w e) : Path J T (f-g) (v-w) (d-e) := by
  refine ⟨p.continuous.sub q.continuous,?_,p.state.sub q.state,?_,
    p.derivative.sub q.derivative,?_⟩
  · exact fun t ht => (LinearMap.range J.toLinearMap).topologicalClosure.sub_mem
      (p.constraint t ht) (q.constraint t ht)
  · filter_upwards [p.represents,q.represents] with t ht ht'
    rw [Pi.sub_apply,Pi.sub_apply,map_sub,ht,ht']
  · intro t ht
    simp only [Pi.sub_apply,map_sub,p.primitive t ht,q.primitive t ht,
      integral_sub (p.integrable ht.2) (q.integrable ht.2)]
    abel

/-- The dual work integral is absolutely convergent. -/
theorem Path.work : IntegrableOn (fun t => d t (v t)) (Ioc 0 T) := by
  have hc : Continuous (fun a : (V →L[ℝ] ℝ) × V => a.1 a.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (p.derivative.norm.integrable_mul p.state.norm).mono'
    (hc.comp_aestronglyMeasurable (p.derivative.1.prodMk p.state.1))
    (Eventually.of_forall fun t => (d t).le_opNorm _)

/-- Riesz representation transfers the chain rule to the actual dual
work and preserves the continuous mass trace at time zero. -/
theorem Path.balance (hj : Function.Injective J) (ht : t ∈ Icc 0 T) :
    ‖f t‖^2-‖f 0‖^2=2*(∫ s in Ioc 0 t, d s (v s)) := by
  let R := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he (x : H) : R (pivot J x)=J.adjoint x :=
    (InnerProductSpace.toDual ℝ V).symm_apply_apply _
  have a := p.restrict ht.2
  have hd := R.comp_memLp' a.derivative
  have hp (s) (hs : s ∈ Icc (0:ℝ) t) :
      J.adjoint (f s)=J.adjoint (f 0)+∫ r in Ioc 0 s, R (d r) := by
    rw [← he,← he,a.primitive s hs,map_add,R.integral_comp_comm (a.integrable hs.2)]
  have h := chain J hj ht.1 a.state hd a.represents hp
    (a.constraint 0 (left_mem_Icc.mpr ht.1)) (p.constraint t ht)
  rw [h]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ => InnerProductSpace.toDual_symm_apply)

end Energy

end CNSAV.Domain
