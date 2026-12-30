import CNSAV.CanonicalRT
import CNSAV.ElementAnalysis
import CNSAV.PolygonEstimates
import CNSAV.JointEmbedding

/-! Physical inputs for the two mixed spaces and their solenoidal RT projection. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {e : Element} {hs : strong Ω ≤ bounded Ω} {d : Representation (forms hs)}
    {p : Scalar Ω}
variable {β r : ℝ} {S : Sobolev (Velocity Ω)} {D K : Velocity Ω →L[ℝ] Velocity Ω}

/-- The canonical flux element and its two local errors, uniformly
for triangulations with the original geometric shape bound. -/
def CanonicalFamily (Ω : Polygon) (κ A : ℝ) :=
  ∀ {n h} (mesh : Triangulation Ω n h A),
    (∀ i, (mesh.elem i).Shape h κ) → CanonicalRT mesh

/-- Uniform classical approximation theorems on a fixed shape family.
The same enlarged analytical constant is used on every triangulation.
No property of a Stokes kernel or a projected product is postulated. -/
structure ElementTheory (Ω : Polygon) (κ A : ℝ) : Prop where
  /-- The continuous nodal H¹ estimate on affine triangles. -/
  nodal : ∀ {n h} (mesh : Triangulation Ω n h A),
    (∀ i, (mesh.elem i).Shape h κ) → VelocityInterpolation mesh
  /-- Unconstrained scalar approximation at orders one and two. -/
  scalar : ∀ {n h} (mesh : Triangulation Ω n h A),
    (∀ i, (mesh.elem i).Shape h κ) → ScalarInterpolation mesh
  /-- Canonical H(div) interpolant of an arbitrary strong field. -/
  canonical : CanonicalFamily Ω κ A

variable (s : Spaces d.pair (pressure Ω) (coords Ω) mesh e)
    (rt : RTProjection (coords Ω) mesh (helm Ω) D)
    (geom : Geometry mesh κ C) (inf : InfSup mesh e β) (hb : 0 < β) (hβ : 2 ≤ A*β)
    (a : ElementTheory Ω κ A)
    (hd : TraceDensity Ω) (pc : Poincare Ω A) (reg : StokesRegularity Ω A)
    (sol : ∀ x, Stokes x (K x))
include s rt geom inf hb hβ a hd pc reg sol

/-- Derive the full RT and mixed approximation package for the actual
discrete kernel with either shape space. -/
theorem rt_data (ha : 1 ≤ A) :
    RTData d.pair (pressure Ω) (operators Ω) K D (coords Ω) mesh e :=
  ⟨elliptic sol pc reg hd hs ha,
    mixed_estimates s geom (a.nodal _ geom.shape) (a.scalar _ geom.shape) inf hb hβ pc,
    s,coordinates_spec hs,polynomialBounds geom hs,lebesgue hs,rt,helmholtzTests Ω,
    (a.canonical _ geom.shape).interpolation hd hs⟩

/-- Assemble the actual broken Hessian, interpolation hypotheses and
smooth test approximation, retaining the original inf-sup constant. -/
theorem mesh_analysis (hk : 4*κ^2 ≤ A) (diam : Metric.diam Ω.region ≤ A)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) (i : Interpolation (fields hs) S r A)
    (ic : ∃ S', Interpolation (fields hs) S' (1-r) A)
    (dif : DifferenceSpaces (fields hs) (coords Ω) S r A)
    (four : Gagliardo Ω (1/2) A) (finite : Gagliardo Ω r A) :
    MeshAnalysis d.pair (pressure Ω) (operators Ω) K D (coords Ω) mesh e S
      (brokenHessian mesh) r ∧ PotentialApprox d.pair (operators Ω) h A ∧
      TestInterpolation (fields hs) (coords Ω) mesh (core Ω Plane) := by
  have v := a.nodal _ geom.shape
  exact ⟨⟨rt_data s rt geom inf hb hβ a hd pc reg sol i.one,hr,i,ic,dif,
    broken_fields s geom v diam,advection hs (skew hd),four.velocity hs,finite.velocity hs⟩,
    ((a.scalar _ geom.shape).normalized s).2,v.tests geom hk hs⟩

end CNSAV.Domain
