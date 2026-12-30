import CNSAV.LevelAnalysis

/-! Keeping the actual approximation spaces and both mass projections fixed as the analytical order varies. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
open Scale LocalLoad
variable {a b t : ℝ}

/-- Increase an analytical bound without changing the cell maps, test spaces,
orthogonal projections, weak gradient norm or convection load. -/
def Level.enlarge (l : Level Ω A e) (ha : A ≤ a) : Level Ω a e where
  boundedness := l.boundedness
  size := l.size
  count := l.count
  triangulation := l.triangulation.enlarge ha
  space := l.space
  shapes := ⟨by cases e <;> exact l.shapes.velocity,l.shapes.pressure⟩
  flux := l.flux
  rt := ⟨l.rt.localShape,l.rt.solenoidal,l.rt.test⟩
  convection := l.convection
  joint := l.joint
  scheme := l.scheme

variable {l : Level Ω A e}

/-- A family with one inf-sup constant retains its exact mixed pair when
the coefficient of the fractional estimates is selected anew. -/
theorem ClassicalEstimates.at_order (p : ClassicalEstimates Ω A r C)
    (hb : FamilyBounds B A β C M a) (hr : r ∈ Ioo (0:ℝ) (1/2)) (hp : 0 < β)
    (sol : ∀ x, Stokes x (K x)) (hm : PolynomialConstant M)
    (inf : InfSup l.triangulation e β) :
    (l.enlarge (p.shape.trans hb.lower)).Analysis K r := by
  have ha := p.shape.trans hb.lower
  exact p.analysis hb hr hp sol (l := l.enlarge ha)
    (l.triangulation.geometry ha hm hb.inverse) (inf.enlarge ha)

end CNSAV.Domain
