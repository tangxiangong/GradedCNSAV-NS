import CNSAV.ModulusRadius

/-! Fubini estimate of the disk modulus across all positive radii. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}

/-- Sharp integral bound for the disk average against the K weight,
with no dependence on a smoothing scale or a finite-dimensional space. -/
theorem disk_integral (hr : 0 < r) (hx : x ∈ (wholeLow r).space) :
    IntegrableOn (fun d => d^(-2*r-3)*disk x d) (Ioi (0:ℝ)) ∧
    (∫ d in Ioi (0:ℝ), d^(-2*r-3)*disk x d) ≤
      (2+2*r)⁻¹*‖(jump_graph Plane volume r).map x‖^2 := by
  have h := (translation x).integrate hr (weighted hx).1
  have he (d : ℝ) : (translation x).ballMass volume d = disk x d := by
    have he : {p | (translation x).radius p ≤ d}=closedBall (0:Plane) d := by
      ext p
      simp [translation,mem_closedBall]
    rw [Profile.ballMass,he]
    rfl
  simp_rw [he] at h
  rw [← (weighted hx).2]
  exact h

end Upper

end CNSAV.Domain
