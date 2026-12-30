import CNSAV.StreamProfile
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! A smooth potential of a closed real one-form on the plane, with its derivative computed on radial segments. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {L : Plane → Plane →L[ℝ] ℝ} {x y z : Plane} {s t : ℝ}

/-- Scalar line integral from the origin. -/
noncomputable def radialPrimitive (L : Plane → Plane →L[ℝ] ℝ) (x : Plane) :=
  ∫ t in (0:ℝ)..1, L (t • x) x

private theorem segment_diff (F : Plane → ℝ → ℝ) (D : Plane → ℝ → Plane →L[ℝ] ℝ)
    (hc : ∀ x, Continuous (F x)) (hd : Continuous (Function.uncurry D))
    (he : ∀ x t, HasFDerivAt (fun y => F y t) (D x t) x) (x : Plane) :
    HasFDerivAt (fun y => ∫ t in (0:ℝ)..1, F y t) (∫ t in (0:ℝ)..1, D x t) x := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hd.continuousOn
  have h : Continuous (D x) := hd.comp (continuous_const.prodMk continuous_id)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := D) (bound := fun _ => C) zero_lt_one
    (Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
    ((hc x).intervalIntegrable _ _) h.aestronglyMeasurable ?_
    intervalIntegrable_const (Eventually.of_forall fun t _ y _ => he y t)
  filter_upwards with t ht y hy
  rw [uIoc_of_le zero_le_one] at ht
  exact hC (y,t) ⟨ball_subset_closedBall hy,ht.1.le,ht.2⟩

/-- Differentiating the radial product with respect to its endpoint
gives the radial derivative of t times the one-form exactly when
the derivative of the one-form is symmetric. -/
theorem radial_derivative (hl : ContDiff ℝ ∞ L)
    (hs : ∀ x y z, fderiv ℝ L x y z=fderiv ℝ L x z y) (x : Plane) :
    HasFDerivAt (radialPrimitive L) (L x) x := by
  let D (x : Plane) (t : ℝ) := L (t • x)+t • (fderiv ℝ L (t • x) x)
  have h := hl.differentiable (by simp)
  have hc : Continuous (Function.uncurry D) := by
    have ht : Continuous (fun p : Plane × ℝ => p.2 • p.1) := continuous_snd.smul continuous_fst
    exact (hl.continuous.comp ht).add (continuous_snd.smul
      (((hl.continuous_fderiv (by simp)).comp ht).clm_apply continuous_fst))
  have hd (y : Plane) (t : ℝ) :
      HasFDerivAt (fun z => L (t • z) z) (D y t) y := by
    have h₁ := hasFDerivAt_id (𝕜 := ℝ) (x := y)
    have h₂ := (h (t • y)).hasFDerivAt.comp y (h₁.const_smul t)
    convert h₂.clm_apply h₁ using 1
    ext z
    simp [D,hs (t • y) y z]
  have ht (t : ℝ) : HasDerivAt (fun r : ℝ => r • L (r • x)) (D x t) t := by
    have hx : HasDerivAt (fun r : ℝ => r • x) x t := by
      simpa using (hasDerivAt_id' t).smul_const x
    convert (hasDerivAt_id' t).smul ((h (t • x)).hasFDerivAt.comp_hasDerivAt t hx) using 1
    simp [D,add_comm]
  have hd' : Continuous (D x) := hc.comp (continuous_const.prodMk continuous_id)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => ht t) (hd'.intervalIntegrable _ _)
  simp only [one_smul,zero_smul,sub_zero] at hi
  have h₁ := segment_diff (fun x t => L (t • x) x) D
    (fun y => (hl.continuous.comp (continuous_id.smul continuous_const)).clm_apply continuous_const)
    hc hd x
  rwa [hi] at h₁

/-- The primitive has the same smoothness as its differential. -/
theorem radial_smooth (hl : ContDiff ℝ ∞ L)
    (hs : ∀ x y z, fderiv ℝ L x y z=fderiv ℝ L x z y) :
    ContDiff ℝ ∞ (radialPrimitive L) := by
  have h := radial_derivative hl hs
  rw [contDiff_infty_iff_fderiv,show fderiv ℝ (radialPrimitive L)=L from
    funext (fun x => (h x).fderiv)]
  exact ⟨fun x => (h x).differentiableAt,hl⟩

end CNSAV.Domain
