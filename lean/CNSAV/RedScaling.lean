import CNSAV.RedChildren

/-! Exact scaling of the maximal diameter, frame bounds and area under midpoint subdivision. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
open Fan
namespace Red

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}
variable {h A : ℝ} {n : ℕ} {m : Triangulation Ω n h A}
    {k l : Option (Fin 3)} {f : Plane → ℝ} {a₀ b₀ : Option Plane}
open scoped Pointwise

/-- Each subdivision halves the physical diameter. -/
theorem diameter (T : Triangle) (k : Option (Fin 3)) :
    diam (child T k).cell=diam T.cell/2 := by
  let c := T.map (offset k)-ratio k • T.origin
  have he : (child T k).cell=(fun z => z+c) '' (ratio k • T.cell) := by
    rw [Triangle.cell,Triangle.cell,show (child T k).map=(fun z => z+c) ∘
      (fun z => ratio k • z) ∘ T.map from funext (homothety T k),image_comp,image_comp]
    rfl
  rw [he,(isometry_add_right _).diam_image,diam_smul₀,Real.norm_eq_abs,abs_ratio]
  ring

/-- Area contracts by exactly four, for either sign of the frame. -/
theorem area (T : Triangle) (k : Option (Fin 3)) : (child T k).jac=T.jac/4 := by
  rw [Triangle.jac,Triangle.jac,plane_det,plane_det]
  simp only [ContinuousLinearEquiv.coe_coe,frame,PiLp.smul_apply,smul_eq_mul]
  rw [show ∀ x y z w : ℝ, ratio k*x*(ratio k*y)-ratio k*z*(ratio k*w)=
      (ratio k)^2*(x*y-z*w) by intros; ring,abs_mul,abs_pow,abs_ratio]
  ring

/-- Distances between corresponding points scale by the absolute ratio. -/
theorem lengths (T : Triangle) (k : Option (Fin 3)) (x y : Plane) :
    ‖(child T k).map x-(child T k).map y‖=‖T.map x-T.map y‖/2 := by
  rw [homothety,homothety,add_sub_add_right_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_ratio]
  ring

/-- The original shape coefficient is valid on every child with scale h/2. -/
theorem uniform (ht : T.Shape h A) (k : Option (Fin 3)) : (child T k).Shape (h/2) A := by
  refine ⟨half_pos ht.pos,ht.one,?_,?_,?_⟩
  · intro x y
    rw [lengths]
    rw [show h/2/A*‖x-y‖=h/A*‖x-y‖/2 by ring]
    exact div_le_div_of_nonneg_right (ht.lower x y) (by norm_num)
  · intro x y
    rw [lengths]
    linarith only [ht.upper x y]
  · rw [area]
    linarith only [ht.area]

end Red

end CNSAV.FEM
