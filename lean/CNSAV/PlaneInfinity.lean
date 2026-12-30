import CNSAV.PowerSeriesBound
import CNSAV.CriticalSlope
import CNSAV.OrdinaryPlane

/-! Full-plane boundedness from an exact geometric majorant at the supercritical order. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
variable {a b c P D : ℝ} {G : Whole Tensor}
open Critical

/-- Supercritical embedding of the unrestricted plane space, obtained by
telescoping averages and taking an almost-everywhere convergent subsequence. -/
theorem high_embedding (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ A : ℝ, ∀ x ∈ (wholeHigh r).space,
      MemLp x ⊤ volume ∧ planeLp 0 x ≤ A*(wholeHigh r).size x := by
  obtain ⟨M,hm,hM⟩ := density_fourth
  obtain ⟨C,hc,h⟩ := slope hr
  let q : ℝ := (1/2)^2
  have hq : q ∈ Ioo (0:ℝ) 1 := by unfold q; norm_num
  let L := (q^(r-1)+q)/(1-q^r)
  have hq' := hq.1
  have hl : 0 ≤ L := div_nonneg (by positivity)
    (sub_pos.mpr (Real.rpow_lt_one hq'.le hq.2 hr.1)).le
  refine ⟨M^2+L*C,?_⟩
  intro x hx
  have hn := (wholeHigh r).nonneg x
  have hv : ‖x‖ ≤ (wholeHigh r).size x :=
    le_add_of_nonneg_right ((fractionalClass Tensor volume r).nonneg _)
  have hs (n : ℕ) (t : Plane) :
      ‖convolve (scaledDensity ((1*(1/2:ℝ)^n)^2)) x t‖ ≤ (M^2+L*C)*(wholeHigh r).size x := by
    have he := series_bound hr.1 hq (mul_nonneg hc hn) (h x hx) n t
    rw [one_mul,show ((1/2:ℝ)^n)^2=q^n by unfold q; rw [← pow_mul,← pow_mul,Nat.mul_comm]]
    have hu := smoothed_value hM one_pos x t
    rw [one_pow,div_one] at hu
    rw [add_mul,mul_assoc L]
    exact he.trans (add_le_add (hu.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))) le_rfl)
  obtain ⟨σ,_,hg⟩ := smooth_subsequence one_pos x
  have hb : ∀ᵐ t ∂volume, ‖x t‖ ≤ (M^2+L*C)*(wholeHigh r).size x := by
    filter_upwards [hg] with t ht
    exact le_of_tendsto ht.norm (Eventually.of_forall fun n => hs (σ n) t)
  refine ⟨memLp_top_of_bound (Lp.aestronglyMeasurable x) _ hb,?_⟩
  rw [planeLp,index_zero,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hb)).trans_eq (ENNReal.toReal_ofReal (by positivity))

end Upper

end CNSAV.Domain
