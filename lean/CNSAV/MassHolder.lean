import CNSAV.LebesgueNorm

/-! Hölder and interpolation for the actual mass-space norms,
including an endpoint factor in L∞. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {v w : Mass Ω E} {t : ℝ}

/-- The L² norm of a pointwise product at complementary indices
is bounded by the two Lq norms. No measure factor occurs. -/
theorem product_bound {Y : Type*} [NormedAddCommGroup Y]
    {f : Plane → E} {g : Plane → F} (ht : t ∈ Icc (0:ℝ) 1)
    (hf : MemLp f (index t) (area Ω)) (hg : MemLp g (index (1-t)) (area Ω))
    (B : E → F → Y) (hb : ∀ x y, ‖B x y‖ ≤ ‖x‖*‖y‖) :
    (eLpNorm (fun z => B (f z) (g z)) 2 (area Ω)).toReal ≤
      (eLpNorm f (index t) (area Ω)).toReal*(eLpNorm g (index (1-t)) (area Ω)).toReal := by
  letI := index_holder ht
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
    (p := index t) (q := index (1-t)) (r := 2) hf.1 hg.1 B 1
    (Eventually.of_forall fun x => by simpa using hb (f x) (g x))
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.2.ne hg.2.ne) (by simpa using h)

/-- Product of two lengths belongs to L² at the same indices. -/
theorem norm_product_mem {f : Plane → E} {g : Plane → F} (ht : t ∈ Icc (0:ℝ) 1)
    (hf : MemLp f (index t) (area Ω)) (hg : MemLp g (index (1-t)) (area Ω)) :
    MemLp (fun z => ‖f z‖*‖g z‖) 2 (area Ω) := by
  letI := index_holder ht
  exact hg.norm.mul hf.norm

variable [NormedSpace ℝ E]

/-- Direct interpolation of the Lebesgue moments by writing
the norm as a product of powers and applying Hölder at infinity. -/
theorem normAt_interpolate (hv : v ∈ finiteAt Ω E 0) (ht : t ∈ Ioo (0:ℝ) 1) :
    normAt t v ≤ ‖v‖^t*(normAt 0 v)^(1-t) := by
  have hp := ht.1
  have hq := sub_pos.mpr ht.2
  have hm : AEStronglyMeasurable (fun x => ‖v x‖^t) (area Ω) :=
    (Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v).norm
  have h := eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm (index t) hm (fun x => ‖v x‖^(1-t))
  have he : (fun x => ‖v x‖^(1-t)) • (fun x => ‖v x‖^t)=(fun x => ‖v x‖) := by
    ext x
    change ‖v x‖^(1-t)*‖v x‖^t=‖v x‖
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hq.le hp.le,
      sub_add_cancel,Real.rpow_one]
  have h₁ : index t*ENNReal.ofReal t=2 :=
    ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  rw [he,eLpNorm_norm,eLpNorm_norm_rpow _ hq,eLpNorm_norm_rpow _ hp,h₁,
    ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.mpr hq),mul_comm] at h
  rw [finiteAt_iff,index_zero] at hv
  have hc := ENNReal.mul_ne_top
    (ENNReal.rpow_lt_top_of_nonneg hp.le (Lp.eLpNorm_ne_top v)).ne
    (ENNReal.rpow_lt_top_of_nonneg hq.le hv.2.ne).ne
  rw [normAt,normAt,index_zero,Lp.norm_def,ENNReal.toReal_rpow,ENNReal.toReal_rpow,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hc h

end CNSAV.Domain
