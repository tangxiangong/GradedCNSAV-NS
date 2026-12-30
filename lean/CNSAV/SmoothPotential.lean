import CNSAV.LiftPair
import CNSAV.SpectralEstimates
import CNSAV.BallDensity

/-! Inhomogeneous L² characterization and finite-exponent embedding obtained from Fourier inversion. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}

open Potential

/-- The smooth potential has the two required bounds at every order
strictly between zero and one. The common constant is independent
of the field, the domain, the mesh and the time discretization. -/
theorem smooth_potential (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C, SmoothPotential r C := by
  have ha : r/2 ≤ 1 := by linarith [hr.2]
  have hs : 1-r ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hr.2,sub_lt_self _ hr.1⟩
  obtain ⟨c,hc⟩ := Critical.full_density
  let M := Critical.cost (1-r) c*(1+Real.sqrt (unitFactor (1-r)))*2
  obtain ⟨C,h₀,h₁,h₂⟩ := ((eventually_ge_atTop M).and
    ((eventually_ge_atTop (1+Real.sqrt (unitFactor r))).and
      (eventually_ge_atTop (Real.sqrt (1+(unitFactor r)⁻¹))))).exists
  refine ⟨C,?_,?_⟩
  · intro v hv
    obtain ⟨F,w,hv',hw,he⟩ := lift_pair ha hv
    have h := Critical.embedding hs hc (v := w) (hw.jump hs).1
    rw [sub_sub_cancel] at h
    refine ⟨h.1.ae_eq he,?_⟩
    change (eLpNorm _ (index r) volume).toReal ≤ _
    rw [← eLpNorm_congr_ae he]
    apply h.2.trans
    apply (mul_le_mul_of_nonneg_left (middle_bound hr hv' hw (smooth_subset_first hv))
      (show 0 ≤ Critical.cost (1-r) c from Real.sqrt_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right h₀ (wholeFirst.nonneg v))
    unfold M
    exact le_of_eq (by ring)
  · intro v hv
    obtain ⟨F,w,hv',hw,he⟩ := lift_pair ha hv
    rw [lift_mass he]
    exact ⟨(Lp.memLp w).ae_eq he,
      (lower hr hv' hw).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)),
      (upper hr hv' hw).trans (mul_le_mul_of_nonneg_right h₂ ((wholeLow r).nonneg _))⟩

end CNSAV.Domain
