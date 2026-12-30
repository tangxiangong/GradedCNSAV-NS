import CNSAV.RTEdgeLift

/-! Affine vector reproduction by the six edge moments before adding the cell correction. -/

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

/-- The reference flux is a continuous linear functional of the vector. -/
noncomputable def direction (j : Fin 3) : Plane →L[ℝ] ℝ :=
  let e := (side j).2-(side j).1
  e 1 • EuclideanSpace.proj (𝕜 := ℝ) 0-e 0 • EuclideanSpace.proj (𝕜 := ℝ) 1

/-- Value of the normal functional with the orientation induced by the reference cell. -/
theorem direction_apply (j : Fin 3) (x : Plane) : direction j x=flux j x := by
  simp [direction,flux,signedArea,mul_comm]

/-- A global affine vector field has an affine normal trace in every parametrization. -/
theorem affine_trace (v : Plane) (L : Plane →L[ℝ] Plane) (j : Fin 3) (s : ℝ) :
    fit (trace (fun x => v+L x) j) s=trace (fun x => v+L x) j s := by
  have he : trace (fun x => v+L x) j=fun t =>
      direction j (v+L (side j).1)+direction j (L ((side j).2-(side j).1))*t := by
    ext t
    rw [trace,← direction_apply,refSide,map_add L,map_smul L,← add_assoc,map_add,
      map_smul,smul_eq_mul,mul_comm t]
  rw [he,fit_affine]

/-- For affine input the fitted normal data determine its three actual vertex values. -/
theorem affine_vertices (v : Plane) (L : Plane →L[ℝ] Plane) (x : Plane) :
    edgeLift (data (fun x => v+L x)) x=
      (1-x 0-x 1) • v+x 0 • (v+L (axis 0))+x 1 • (v+L (axis 1)) := by
  let f := fun x => v+L x
  have he (j : Fin 3) : data f j=(flux j (f (side j).1),flux j (f (side j).2)) := by
    unfold data f
    rw [affine_trace,affine_trace]
    simp [trace,refSide]
  have h₀ (w : Plane) : flux 0 w= -w 1 := (flux_eq w).1
  have h₁ (w : Plane) : flux 1 w=w 0+w 1 := (flux_eq w).2.1
  have h₂ (w : Plane) : flux 2 w= -w 0 := (flux_eq w).2.2
  change edgeLift (data f) x=_
  ext i
  fin_cases i <;> simp [edgeLift,he,h₀,h₁,h₂,side,f] <;> ring

/-- Exact affine reproduction by the edge lift on the entire plane. -/
theorem reproduce_lift (v : Plane) (L : Plane →L[ℝ] Plane) :
    edgeLift (data (fun x => v+L x))=fun x => v+L x := by
  funext x
  rw [affine_vertices]
  have e := congrArg L (axis_expansion x)
  rw [map_add,map_smul,map_smul] at e
  rw [← e]
  module

end Raviart

end CNSAV.Domain
