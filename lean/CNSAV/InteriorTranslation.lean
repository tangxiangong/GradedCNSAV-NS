import CNSAV.LocalTranslations
import CNSAV.RadialWeight

/-! The interior difference quotient bound and the integrated fractional costs at fixed displacement. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}
namespace Increment
variable {φ : Plane → ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- The first-order estimate on the full overlap for the zero
representatives of the field and its interior derivative. -/
theorem local_shift (a : LocalH1 Ω.region f g) (z : Plane) :
    IntegrableOn (fun x => ‖f x-f (x+z)‖^2) (overlap Ω z) ∧
      (∫ x in overlap Ω z, ‖f x-f (x+z)‖^2) ≤ ‖z‖^2*massSq g := by
  obtain ⟨B⟩ := Ω.radii
  have hf := (memLp_two_iff_integrable_sq_norm a.measurable.aestronglyMeasurable).mpr a.mass
  have hg := (memLp_two_iff_integrable_sq_norm a.derivative).mpr a.energy
  let X := hf.toLp f
  let G := hg.toLp g
  have he : X =ᵐ[volume] f := hf.coeFn_toLp
  have hd : WeakDerivative Ω.region X G := a.weak.congr
    (ae_restrict_of_ae he.symm) (ae_restrict_of_ae hg.coeFn_toLp.symm)
  obtain ⟨hi,hb⟩ := from_weak B hd z
  have h : (fun x => ‖X x-X (x+z)‖^2) =ᵐ[volume.restrict (overlap Ω z)]
      (fun x => ‖f x-f (x+z)‖^2) := by
    apply ae_restrict_of_ae
    filter_upwards [he,(measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq he]
      with x hx hy
    exact congrArg₂ (fun x y => ‖x-y‖^2) hx hy
  rw [integral_congr_ae h,show ‖G‖^2=massSq g from l2_square hg] at hb
  exact ⟨hi.congr_fun_ae h,hb⟩

/-- The fractional difference at an ordered pair, restricted to
the polygon in each slot. -/
noncomputable def pair (Ω : Polygon) (r : ℝ) (f : Plane → E) :=
  (Ω.region ×ˢ Ω.region).indicator (differences r f)

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
/-- At fixed displacement the two indicators combine to the
overlap condition. -/
theorem pair_formula (Ω : Polygon) (r : ℝ) (f : Plane → E) (x z : Plane) :
    pair Ω r f (x,z+x) =
      (overlap Ω z).indicator (fun y => ‖f y-f (y+z)‖^2) x / ‖z‖^(2+2*r) := by
  by_cases h : x ∈ overlap Ω z
  · have hp : (x,z+x) ∈ Ω.region ×ˢ Ω.region := ⟨h.1,by rw [add_comm]; exact h.2⟩
    rw [pair,indicator_of_mem hp,indicator_of_mem h,differences]
    simp only [add_comm z x,sub_add_cancel_left,norm_neg]
  · have hp : (x,z+x) ∉ Ω.region ×ˢ Ω.region :=
      fun ht => h ⟨ht.1,by change x+z ∈ Ω.region; rw [add_comm]; exact ht.2⟩
    rw [pair,indicator_of_notMem hp,indicator_of_notMem h,zero_div]

/-- The numerator contributes a full power of displacement squared.
All pairs vanish beyond the diameter and at zero. -/
theorem pair_bound (a : LocalH1 Ω.region f g) (hr : 0 < r) (z : Plane) :
    Integrable (fun x => pair Ω r f (x,z+x)) ∧
      (∫ x, pair Ω r f (x,z+x)) ≤ radial Ω r z*massSq g := by
  obtain ⟨hi,hb⟩ := local_shift a z
  simp_rw [pair_formula]
  refine ⟨(hi.integrable_indicator (overlap_meas Ω z)).div_const _,?_⟩
  rw [integral_div,integral_indicator (overlap_meas Ω z)]
  by_cases he : ‖z‖ ≤ diam Ω.region
  · refine (div_le_div_of_nonneg_right hb (by positivity)).trans_eq ?_
    rw [radial,indicator_of_mem (mem_Iic.mpr he)]
    by_cases hz : z=0
    · simp [hz,Real.zero_rpow (by linarith : -(2*r)≠0)]
    have hp := norm_pos_iff.mpr hz
    rw [Real.rpow_neg hp.le,Real.rpow_add hp 2 (2*r),Real.rpow_two]
    field_simp
  · have h : overlap Ω z=∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      apply he
      have hh := dist_le_diam_of_mem Ω.bounded (show x+z ∈ Ω.region from hx.2) hx.1
      rwa [dist_eq_norm,add_sub_cancel_left] at hh
    rw [h,setIntegral_empty,zero_div,radial,indicator_of_notMem (mt mem_Iic.mp he),zero_mul]

end Increment

end CNSAV.Domain
