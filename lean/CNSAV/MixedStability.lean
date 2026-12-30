import CNSAV.MixedSupremum
import CNSAV.ConjugateL2
import CNSAV.PressureTest

/-! Uniform mixed stability from the geometry of the polygon and the element tests. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed

/-- A divergence test for every mean-zero pressure on the given polygon.
Its cost is independent of all spatial and temporal discretizations. -/
theorem continuous_divergence (Ω : Polygon) : ∃ C : ℝ, 0 < C ∧ ContinuousTest Ω C := by
  obtain ⟨B⟩ := Ω.radii
  refine ⟨_,?_,Conjugacy.continuous_test (Conjugacy.friedrichs B) (Real.sqrt_nonneg _)⟩
  positivity

/-- The same lower bound works for all MINI meshes and all Taylor–Hood
meshes having an interior vertex in each cell, for a fixed shape bound. -/
theorem uniform (Ω : Polygon) (ha : 1 ≤ A) :
    ∃ β : ℝ, 0 < β ∧ ∀ (e : Element) (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h A),
      InteriorRows mesh e → InfSup mesh e β := by
  obtain ⟨_,hc,ht⟩ := continuous_divergence Ω
  exact discrete ht hc ha

end Mixed

end CNSAV.Domain
