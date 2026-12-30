import CNSAV.RTReferenceField

/-! The finite-dimensional data map for the interpolant is linear with values in reference L². -/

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

/-- The two internal moment equations depend linearly on the full data. -/
noncomputable def solve : ((Fin 3 → ℝ × ℝ) × Plane) →ₗ[ℝ] Plane where
  toFun p := parameter p.1 p.2
  map_add' p q := by
    have he (x) : edgeLift (p.1+q.1) x=edgeLift p.1 x+edgeLift q.1 x :=
      map_add (liftAt x) _ _
    simp only [parameter,Prod.fst_add,Prod.snd_add,he,integral_add
      (on_reference (lift_smooth _).continuous) (on_reference (lift_smooth _).continuous)]
    ext i
    fin_cases i <;> simp [correct] <;> ring
  map_smul' a p := by
    simp only [parameter,Prod.smul_fst,Prod.smul_snd,lift_smul,integral_smul,RingHom.id_apply]
    ext i
    fin_cases i <;> simp [correct] <;> ring

/-- With position fixed, the internal correction is linear in its vector parameter. -/
noncomputable def bubbleAt (x : Plane) : Plane →ₗ[ℝ] Plane where
  toFun v := bubble v x
  map_add' v w := by
    ext i
    simp only [bubble_coord,PiLp.add_apply]
    ring
  map_smul' a v := by
    ext i
    simp only [bubble_coord,PiLp.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

/-- Evaluation of the reconstructed polynomial as a linear map on its eight data. -/
noncomputable def evaluate (x : Plane) : ((Fin 3 → ℝ × ℝ) × Plane) →ₗ[ℝ] Plane :=
  (liftAt x).comp (LinearMap.fst _ _ _)+(bubbleAt x).comp solve

/-- Assembly into the reference mass space. Its operator norm is a
single constant on the reference element, independent of the physical mesh. -/
noncomputable def assemble : ((Fin 3 → ℝ × ℝ) × Plane) →L[ℝ]
    Lp Plane 2 (volume.restrict (interior reference)) :=
  LinearMap.toContinuousLinearMap {
    toFun p := (compact_mass compact_reference (field_smooth p.1 p.2).continuous).toLp _
    map_add' p q := by
      have he : field (p+q).1 (p+q).2=field p.1 p.2+field q.1 q.2 :=
        funext fun x => map_add (evaluate x) _ _
      simp only [he]
      exact MemLp.toLp_add _ _
    map_smul' a p := by
      have he : field (a • p).1 (a • p).2=a • field p.1 p.2 :=
        funext fun x => map_smul (evaluate x) _ _
      simp only [he]
      exact MemLp.toLp_const_smul a _ }

end Raviart

end CNSAV.Domain
