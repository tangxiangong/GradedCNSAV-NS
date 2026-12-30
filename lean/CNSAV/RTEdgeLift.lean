import CNSAV.RTBubble
import CNSAV.EdgeMoments

/-! An affine vector field with six prescribed endpoint fluxes in reference coordinates. -/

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

/-- Affine reconstruction from two outward fluxes at each vertex.
The traces are listed in positive orientation along each reference side. -/
noncomputable def edgeLift (d : Fin 3 → ℝ × ℝ) (x : Plane) : Plane :=
  (1-x 0-x 1) • !₂[-(d 2).2,-(d 0).1]+
    x 0 • !₂[(d 1).1+(d 0).2,-(d 0).2]+
    x 1 • !₂[-(d 2).1,(d 1).2+(d 2).1]

/-- The lift is smooth on the entire plane. -/
theorem lift_smooth (d : Fin 3 → ℝ × ℝ) : ContDiff ℝ ∞ (edgeLift d) := by
  have hp (j : Fin 2) : ContDiff ℝ ∞ (fun x : Plane => x j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact ((((contDiff_const.sub (hp 0)).sub (hp 1)).smul contDiff_const).add
    ((hp 0).smul contDiff_const)).add ((hp 1).smul contDiff_const)

/-- Restricting the lift in the normal direction recovers the affine trace
determined by the two prescribed values on that side. -/
theorem lift_flux (d : Fin 3 → ℝ × ℝ) (j : Fin 3) (t : ℝ) :
    flux j (edgeLift d (refSide j t))=(1-t)*(d j).1+t*(d j).2 := by
  obtain ⟨h₀,h₁,h₂⟩ := refSide_eq t
  fin_cases j
  · erw [h₀,(flux_eq _).1]
    simp [edgeLift]
    ring
  · erw [h₁,(flux_eq _).2.1]
    simp [edgeLift]
    ring
  · erw [h₂,(flux_eq _).2.2]
    simp [edgeLift]

/-- At each point the lift gives a linear value in the six edge parameters. -/
noncomputable def liftAt (x : Plane) : (Fin 3 → ℝ × ℝ) →ₗ[ℝ] Plane where
  toFun d := edgeLift d x
  map_add' d e := by ext i; fin_cases i <;> simp [edgeLift] <;> ring
  map_smul' a d := by ext i; fin_cases i <;> simp [edgeLift] <;> ring

/-- Outward flux of a continuous vector field as a function of the side parameter. -/
noncomputable def trace (f : Plane → Plane) (j : Fin 3) (t : ℝ) :=
  flux j (f (refSide j t))

/-- Continuity of the input to the scalar projection on each reference edge. -/
theorem trace_continuous (hf : Continuous f) (j : Fin 3) : Continuous (trace f j) := by
  have hp (i : Fin 2) : Continuous (fun x : Plane => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hc : Continuous (refSide j) := continuous_const.add (continuous_id.smul continuous_const)
  exact (((hp 0).comp (hf.comp hc)).mul continuous_const).sub
    (((hp 1).comp (hf.comp hc)).mul continuous_const)

/-- Assemble the six normal flux coefficients of the reference interpolant. -/
noncomputable def data (f : Plane → Plane) (j : Fin 3) :=
  (fit (trace f j) 0,fit (trace f j) 1)

/-- The affine reconstruction has the projected normal trace at every parameter. -/
theorem data_flux (hf : Continuous f) (j : Fin 3) (t : ℝ) :
    trace (edgeLift (data f)) j t=fit (trace f j) t := by
  rw [trace,lift_flux,fit_line (trace_continuous hf j)]
  rfl

end Raviart

end CNSAV.Domain
