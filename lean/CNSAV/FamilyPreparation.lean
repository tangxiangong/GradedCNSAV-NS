import CNSAV.LevelRates
import CNSAV.UnpredictedFailure

/-! Raw triangulations, classical domain coefficients and preparation of the stationary inverse on the whole family. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}

/-- A uniform refining family of input meshes, specifying only
triangles, diameters and the original mixed inf-sup condition. -/
structure MeshFamily (Ω : Polygon) (κ β : ℝ) (e : Element) where
  /-- Actual number of cells at each level. -/
  count : ℕ → ℕ
  /-- Actual diameters. -/
  size : ℕ → ℝ
  /-- Conforming meshes of the given domain with common shape bounds. -/
  mesh : ∀ i, Triangulation Ω (count i) (size i) κ
  /-- Common mixed inf-sup lower bound. -/
  stable : ∀ i, InfSup (mesh i) e β
  /-- Refinement in the spatial variable alone. -/
  small : Tendsto size atTop (𝓝 0)

/-- Fix a strictly subcritical auxiliary order without using the
grading exponent or a spatial error loss. -/
theorem quarter_order : (1/4 : ℝ) ∈ Ioo (0:ℝ) (1/2) := by constructor <;> norm_num

/-- Fix all auxiliary constants and the actual weak Stokes inverse
before the choice of element, spatial mesh and time partition. -/
theorem Literature.prepare (lit : ClassicalResults Ω) (hκ : 1 ≤ κ) (hb : 0 < β)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    ∃ (B : Radii Ω) (C M A : ℝ) (K : Velocity Ω →L[ℝ] Velocity Ω),
      ClassicalEstimates Ω κ r C ∧ FamilyBounds B κ β C M A ∧ PolynomialConstant M ∧
      (Domain.strong Ω ≤ bounded Ω) ∧ (∀ x, Stokes x (K x)) := by
  obtain ⟨B⟩ := Ω.radii
  obtain ⟨C,a⟩ := Literature.estimates lit hκ r hr
  obtain ⟨_,hs⟩ := lit.strong r hr
  obtain ⟨M,ref⟩ := polynomial_constant
  obtain ⟨A,b⟩ := family_bounds B κ C M hb
  obtain ⟨K,sol⟩ := StokesRegularity.operator a.poincare a.stokes (trace_density Ω)
  exact ⟨B,C,M,A,K,a,b,ref,hs.boundedness,sol⟩

end CNSAV.Domain
