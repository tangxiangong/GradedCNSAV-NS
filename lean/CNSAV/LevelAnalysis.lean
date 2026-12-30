import CNSAV.ClassicalEstimates
import CNSAV.LevelEstimates

/-! Construction of the actual mixed and Raviart–Thomas spaces and all estimates on any given mesh. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {e : Element} {hs : strong Ω ≤ bounded Ω} {d : Representation (forms hs)}
    {p : Scalar Ω}
variable {β r : ℝ} {S : Sobolev (Velocity Ω)} {D K : Velocity Ω →L[ℝ] Velocity Ω}
variable {B : Radii Ω} {M : ℝ}
open Paper
variable {l : Level Ω A e} {x : Velocity Ω} {T α A₀ d₀ ε R : ℝ}
  {f : ℝ → Velocity Ω}

/-- The level uses every affine map of the supplied triangulation,
in precisely the original order, and the original maximum diameter. -/
def Level.onMesh (l : Level Ω A e) (mesh : Triangulation Ω n h κ) :=
  l.size=h ∧ ∃ hn : l.count=n, ∀ i, l.triangulation.elem i=mesh.elem (Fin.cast hn i)

/-- Estimates tied to one particular realization of the mixed pair.
Their construction uses only ordinary analytical inputs. -/
structure Level.Analysis (l : Level Ω A e) (K : Velocity Ω →L[ℝ] Velocity Ω)
    (r : ℝ) : Prop where
  /-- Both fractional orders and the actual elementwise differential. -/
  mesh : MeshAnalysis l.space.pair (pressure Ω) (operators Ω) K l.flux (coords Ω)
    l.triangulation e (sobolev Ω r) (brokenHessian l.triangulation) r
  /-- Normalized pressure approximation at order two. -/
  pressure : PotentialApprox l.space.pair (operators Ω) l.size A
  /-- Compact test interpolation including the gradient supremum. -/
  tests : TestInterpolation (fields l.boundedness) (coords Ω) l.triangulation (core Ω Plane)

variable (a : ClassicalEstimates Ω κ r C) (b : FamilyBounds B κ β C M A)
  (hr : r ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < β) (sol : ∀ x, Stokes x (K x))

include a b hr hb sol

/-- Insert the two ordinary interpolation theorems and the element
estimates into the physical mixed and broken-space argument. -/
theorem ClassicalEstimates.analysis (geom : Geometry l.triangulation κ M)
    (inf : InfSup l.triangulation e β) : l.Analysis K r := by
  have hi : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
  have hc : 1-r ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hi.2,by linarith [hr.1]⟩
  have d := physical_differences a.poincare a.one b.broken
    (enlarge_reference a.vector b.lower) (enlarge_reference a.tensor b.lower) l.boundedness
  obtain ⟨m,p,j⟩ := mesh_analysis l.shapes l.rt geom inf hb b.pressure
    (a.element.enlarge a.shape a.one b.lower) (trace_density Ω)
    (a.poincare_bound b) (a.stokes.enlarge b.lower) sol b.nodal b.diameter hr
    (a.interpolation.no_slip a.poincare a.one b.higher hi l.boundedness)
    ⟨_,a.complement.no_slip a.poincare a.one b.higher hc l.boundedness⟩
    d (a.four.enlarge b.lower) (a.finite.enlarge b.lower)
  exact ⟨m,p,j⟩

/-- Construct the level on the input mesh without prescribing any
velocity, pressure, gradient space, projected map or convection bound.
The same inf-sup bound is retained on the stored cell maps. -/
theorem ClassicalEstimates.level (hs : strong Ω ≤ bounded Ω)
    (ref : PolynomialConstant M) (mesh : Triangulation Ω n h κ)
    (inf : InfSup mesh e β) :
    ∃ l : Level Ω A e, l.onMesh mesh ∧ InfSup l.triangulation e β ∧ l.Analysis K r := by
  have hκ := a.shape.trans b.lower
  let grid := mesh.enlarge hκ
  have geom : Geometry grid κ M := mesh.geometry hκ ref b.inverse
  have s : Sampled Ω (coords Ω) := sampled (grad Ω)
  obtain ⟨d,hd⟩ := s.representation (forms hs) grid e (pressure Ω)
    (C := A) (a.poincare_bound b)
  have rt := s.rt_projection (helm Ω) grid
  obtain ⟨G,Z,g⟩ := hd.galerkin (polynomialBounds geom hs) rt (lebesgue hs)
    (advection hs (skew (trace_density Ω)))
  let l : Level Ω A e := ⟨hs,h,n,grid,d,hd,_,rt,G,Z,g⟩
  exact ⟨l,⟨rfl,rfl,fun _ => rfl⟩,inf.enlarge hκ,a.analysis b hr hb sol geom (inf.enlarge hκ)⟩

omit hb sol in
/-- In particular the projection and transport estimates needed for
the first-step obstruction are consequences of the same analysis. -/
theorem ClassicalEstimates.test_bounds (m : l.Analysis K r) : l.Estimates :=
  level_estimates m.mesh (a.polygon b hr l.boundedness) l.scheme m.tests (trace_density Ω)

end CNSAV.Domain
