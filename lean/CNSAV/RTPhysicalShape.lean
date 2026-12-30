import CNSAV.RTPiola
import CNSAV.Polynomials

/-! The transported polynomial belongs to P₁² + x P₁, including for translated elements. -/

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

/-- Pulling a reference linear functional through a translated frame gives
an affine polynomial of the physical coordinates. -/
theorem inverse_linear (T : Triangle) (U : Plane →L[ℝ] ℝ) :
    FEM.Polynomial 1 (fun x => U (T.change.symm x)) := by
  let V := U.comp T.frame.symm.toContinuousLinearMap
  have he : (fun x => U (T.change.symm x))=⇑V-(fun _ => V T.origin) := by
    funext x
    change V (x-T.origin)=V x-V T.origin
    rw [map_sub]
  rw [he]
  exact (FEM.Polynomial.linear _).sub ((FEM.Polynomial.constant _).mono (by decide))

/-- Linear observations of the edge lifting are affine on a physical cell. -/
theorem lift_linear (T : Triangle) (d : Fin 3 → ℝ × ℝ) (U : Plane →L[ℝ] ℝ) :
    FEM.Polynomial 1 (fun x => U (edgeLift d (T.change.symm x))) := by
  have hp (i : Fin 2) : FEM.Polynomial 1 (fun x => T.change.symm x i) :=
    inverse_linear T (EuclideanSpace.proj i)
  have hq := (((FEM.Polynomial.constant 1).mono (show 0 ≤ 1 by decide)).sub (hp 0)).sub (hp 1)
  simp only [edgeLift,map_add,map_smul,smul_eq_mul]
  simp_rw [mul_comm _ (U _)]
  exact ((hq.scale _).add ((hp 0).scale _)).add ((hp 1).scale _)

/-- The affine portion of the internal correction also remains affine. -/
theorem diagonal_linear (T : Triangle) (v : Plane) (U : Plane →L[ℝ] ℝ) :
    FEM.Polynomial 1 (fun x => U (T.change.symm x 0 • (v 0 • axis 0)+
      T.change.symm x 1 • (v 1 • axis 1))) := by
  have hp (i : Fin 2) : FEM.Polynomial 1 (fun x => T.change.symm x i) :=
    inverse_linear T (EuclideanSpace.proj i)
  simp only [map_add,map_smul,smul_eq_mul]
  simp_rw [mul_comm (T.change.symm _ _)]
  exact ((hp 0).scale _).add ((hp 1).scale _)

/-- One common affine multiplier works for both components of the
physical polynomial. The origin term belongs to the affine remainder. -/
theorem physical_shape (T : Triangle) (f : Plane → Plane) :
    ∃ φ, FEM.Polynomial 1 φ ∧ ∀ i, ∃ ψ, FEM.Polynomial 1 ψ ∧
      ∀ x, interpolant T f x i=ψ x+x i*φ x := by
  let p := pulled T f
  let d := data p
  let v := parameter d (∫ x in interior reference, p x)
  let φ := fun x => ⟪v,T.change.symm x⟫
  have hp : FEM.Polynomial 1 φ := inverse_linear T (innerSL ℝ v)
  refine ⟨φ,hp,fun i => ?_⟩
  let U := (EuclideanSpace.proj (𝕜 := ℝ) i).comp T.frame.toContinuousLinearMap
  refine ⟨_,((lift_linear T d U).sub (diagonal_linear T v U)).sub (hp.scale (T.origin i)),?_⟩
  intro x
  have he : U (T.change.symm x)=x i-T.origin i := by
    change T.frame (T.frame.symm (x-T.origin)) i=_
    rw [T.frame.apply_symm_apply,PiLp.sub_apply]
  change U (edgeLift d (T.change.symm x)+bubble v (T.change.symm x))=_
  rw [bubble,map_add,map_sub,map_smul,he]
  simp only [Pi.sub_apply,φ,smul_eq_mul]
  ring

end Raviart

end CNSAV.Domain
