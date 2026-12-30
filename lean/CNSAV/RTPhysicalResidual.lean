import CNSAV.RTReproduction
import CNSAV.RTPiola
import CNSAV.AreaLower

/-! Affine exactness and error transport on the unscaled physical field. -/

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

/-- Pullback by the inverse frame maps a physical affine field to a reference affine field. -/
theorem pull_affine (T : Triangle) (v : Plane) (L : Plane →L[ℝ] Plane) :
    pulled T (fun x => v+L x)=fun x =>
      T.frame.symm (v+L T.origin)+
        (T.frame.symm.toContinuousLinearMap.comp (L.comp T.frame.toContinuousLinearMap)) x := by
  funext x
  simp only [pulled,Triangle.map,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    map_add,add_comm (L (T.frame x)),add_assoc]

/-- Subtracting arbitrary affine data does not change the physical interpolation error. -/
theorem physical_residual (T : Triangle) (hf : Continuous f) (v : Plane)
    (L : Plane →L[ℝ] Plane) (x : Plane) :
    (f x-(v+L x))-interpolant T (fun y => f y-(v+L y)) x=f x-interpolant T f x := by
  let g := fun x => v+L x
  have he : pulled T (fun y => f y-(v+L y))=pulled T f-pulled T g :=
    funext fun _ => map_sub _ _ _
  have hp : project (pulled T g)=pulled T g := by rw [show g=(fun x => v+L x) from rfl,
    pull_affine,affine]
  rw [interpolant,he,project_sub (pulled_continuous _ hf)
    (pulled_continuous _ (continuous_const.add L.continuous)),hp,Pi.sub_apply,map_sub]
  have ha : T.frame (pulled T g (T.change.symm x))=v+L x := by
    rw [pulled,T.frame.apply_symm_apply,
      show T.map (T.change.symm x)=x from T.change.apply_symm_apply _]
  rw [ha,interpolant]
  abel

/-- The physical L² error squared scales with the area and the squared
upper singular value, with the inverse frame still inside the reference field. -/
theorem transport_error (ht : T.Shape h κ) (hf : Continuous f) :
    (∫ x in interior T.cell, ‖f x-interpolant T f x‖^2) ≤
      (κ*h)^2*(T.jac*(∫ x in interior reference,
        ‖pulled T f x-project (pulled T f) x‖^2)) := by
  have h₀ := pulled_continuous T hf
  have hi := on_reference ((h₀.sub (smooth (pulled T f)).continuous).norm.pow 2)
  have hc := hf.sub (polynomial_smooth T f).continuous
  have hj := on_reference ((hc.comp T.change.continuous).norm.pow 2)
  rw [T.cell_integral,smul_eq_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ T.jac_pos.le
  rw [← integral_const_mul]
  apply integral_mono hj (hi.const_mul _)
  intro x
  have he : f (T.map x)-interpolant T f (T.map x)=
      T.frame (pulled T f x-project (pulled T f) x) := by
    rw [mapped,map_sub,pulled,T.frame.apply_symm_apply]
  change ‖f (T.map x)-interpolant T f (T.map x)‖^2 ≤
    (κ*h)^2*‖pulled T f x-project (pulled T f) x‖^2
  rw [he,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((T.frame.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ht.frame_bound (norm_nonneg _))) _

end Raviart

end CNSAV.Domain
