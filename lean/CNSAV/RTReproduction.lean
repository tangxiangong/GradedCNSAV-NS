import CNSAV.RTDataLinearity
import CNSAV.RTAffineData

/-! Affine exactness, subtraction, and the linear bound for the canonical reference projection. -/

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

/-- Reproduction of every affine vector field, including constants. -/
theorem affine (v : Plane) (L : Plane →L[ℝ] Plane) :
    project (fun x => v+L x)=fun x => v+L x := by
  funext x
  unfold project field parameter
  rw [reproduce_lift,sub_self]
  have he : correct 0=0 := by ext i; fin_cases i <;> simp [correct]
  rw [he]
  simp [bubble]

/-- Projecting a difference subtracts the two endpoint normal data. -/
theorem data_sub (hf : Continuous f) (hg : Continuous g) : data (f-g)=data f-data g := by
  funext j
  have he : trace (f-g) j=fun t => trace f j t-trace g j t := by
    funext t
    simp only [trace,← direction_apply,Pi.sub_apply,map_sub]
  rw [data,he,fit_sub (trace_continuous hf j) (trace_continuous hg j),
    fit_sub (trace_continuous hf j) (trace_continuous hg j)]
  rfl

/-- The cell and face conditions define a single linear interpolant on continuous fields. -/
theorem project_sub (hf : Continuous f) (hg : Continuous g) : project (f-g)=project f-project g := by
  funext x
  let p (u : Plane → Plane) := (data u,∫ y in interior reference, u y)
  have he : p (f-g)=p f-p g := by
    apply Prod.ext
    · exact data_sub hf hg
    · simp only [p,Prod.snd_sub,Pi.sub_apply,integral_sub (on_reference hf) (on_reference hg)]
  change evaluate x (p (f-g))=evaluate x (p f)-evaluate x (p g)
  rw [he,map_sub]

/-- Subtracting an affine field before interpolation leaves the error unchanged. -/
theorem residual (hf : Continuous f) (v : Plane) (L : Plane →L[ℝ] Plane) :
    (f-(fun x => v+L x))-project (f-(fun x => v+L x))=f-project f := by
  rw [project_sub hf (continuous_const.add L.continuous),affine]
  abel

/-- Uniform reference L² bound entirely in terms of the eight prescribed data. -/
theorem reference_mass (f : Plane → Plane) :
    (∫ x in interior reference, ‖project f x‖^2) ≤
      (‖assemble‖*‖(data f,∫ x in interior reference, f x)‖)^2 := by
  rw [← l2_square (compact_mass compact_reference (smooth f).continuous)]
  let p := (data f,∫ x in interior reference, f x)
  change ‖assemble p‖^2 ≤ _
  exact pow_le_pow_left₀ (norm_nonneg _) (assemble.le_opNorm p) 2

end Raviart

end CNSAV.Domain
