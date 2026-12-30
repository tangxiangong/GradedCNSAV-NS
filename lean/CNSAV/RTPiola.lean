import CNSAV.RTReferenceField
import CNSAV.TransportTest

/-! Affine transport of the reference RT₁ degrees of freedom in both orientations. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e : Fin 3 → ℝ × ℝ} {L : Plane →L[ℝ] Plane}

/-- Pull back vector values by the inverse frame. The constant Jacobian
in the Piola map cancels between the input and the output. -/
noncomputable def pulled (T : Triangle) (f : Plane → Plane) (x : Plane) :=
  T.frame.symm (f (T.map x))

/-- The physical polynomial obtained from the six edge and two cell moments. -/
noncomputable def interpolant (T : Triangle) (f : Plane → Plane) (x : Plane) :=
  T.frame (project (pulled T f) (T.change.symm x))

/-- Pullback preserves the chosen continuous representative. -/
theorem pulled_continuous (T : Triangle) (hf : Continuous f) : Continuous (pulled T f) :=
  T.frame.symm.continuous.comp (hf.comp T.change.continuous)

/-- The physical representative extends smoothly to the whole plane. -/
theorem polynomial_smooth (T : Triangle) (f : Plane → Plane) :
    ContDiff ℝ ∞ (interpolant T f) :=
  T.frame.toContinuousLinearMap.contDiff.comp ((smooth _).comp T.inverse_smooth)

/-- The physical polynomial on the image of a reference point. -/
theorem mapped (T : Triangle) (f : Plane → Plane) (x : Plane) :
    interpolant T f (T.map x)=T.frame (project (pulled T f) x) := by
  rw [interpolant,show T.change.symm (T.map x)=x from T.change.symm_apply_apply _]

/-- Physical outward flux of the polynomial at any parameter equals the
projected outward flux of the data on that same oriented side. -/
theorem projected_flux (T : Triangle) (hf : Continuous f) (j : Fin 3) (s : ℝ) :
    ⟪interpolant T f (T.point j s),T.normal j⟫=
      fit (fun t => ⟪f (T.point j t),T.normal j⟫) s := by
  simp_rw [T.point_eq,T.normal_dot,mapped,T.frame.symm_apply_apply,fit_scale]
  exact congrArg (T.jac * ·) (normal (pulled_continuous _ hf) j s)

/-- The physical edge equations for all affine test values. -/
theorem face_moment (T : Triangle) (hf : Continuous f) (j : Fin 3) (v : Plane) (a : ℝ) :
    faceMoment T f j v a=faceMoment T (interpolant T f) j v a := by
  let b := fun t => ⟪f (T.point j t),T.normal j⟫
  have hb : Continuous b := (hf.comp (T.point_continuous _)).inner continuous_const
  have he (t) : ⟪v,T.point j t⟫+a=
      (⟪v,T.map (side j).1⟫+a)+⟪v,T.edge j⟫*t := by
    rw [Triangle.point,inner_add_right,real_inner_smul_right]
    ring
  unfold faceMoment
  simp_rw [he,projected_flux T hf]
  exact (moments hb _ _).symm

/-- Cell integrals transform by the constant frame and area factor. -/
theorem transport_integral (T : Triangle) (hf : Continuous f) :
    (∫ x in interior T.cell, f x)=
      T.jac • T.frame (∫ x in interior reference, pulled T f x) := by
  erw [T.cell_integral,← T.frame.toContinuousLinearMap.integral_comp_comm
    (on_reference (pulled_continuous T hf))]
  simp only [ContinuousLinearEquiv.coe_coe,pulled,T.frame.apply_symm_apply]

/-- The vector integral on the actual physical element is unchanged. -/
theorem physical_integral (T : Triangle) (hf : Continuous f) :
    (∫ x in interior T.cell, interpolant T f x)=∫ x in interior T.cell, f x := by
  have he : pulled T (interpolant T f)=project (pulled T f) := by
    funext x
    rw [pulled,mapped,T.frame.symm_apply_apply]
  rw [transport_integral T (polynomial_smooth _ _).continuous,transport_integral T hf,he,cell]

/-- Equality of the constant vector moments used in the commuting argument. -/
theorem cell_moment (T : Triangle) (hf : Continuous f) (v : Plane) :
    cellMoment T f v=cellMoment T (interpolant T f) v := by
  have he (g : Plane → Plane) (hg : Continuous g) :
      cellMoment T g v=innerSL ℝ v (∫ x in interior T.cell, g x) := by
    have hi := (hg.continuousOn.integrableOn_compact
      (μ := volume) T.compact).mono_set interior_subset
    rw [← (innerSL ℝ v).integral_comp_comm hi,cellMoment]
    exact integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
  rw [he _ hf,he _ (polynomial_smooth _ _).continuous,physical_integral T hf]

end Raviart

end CNSAV.Domain
