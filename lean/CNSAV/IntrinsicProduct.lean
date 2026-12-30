import CNSAV.LevelAnalysis
import CNSAV.WholeLeibniz
import CNSAV.MollifiedSpread

/-! The no-slip product and supremum estimates on the whole intrinsic space of order one plus r. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
open Scale LocalLoad
variable {a b t : ℝ}

/-- The unrestricted order 1+r embedding and the sharper no-slip
supremum and convection inequalities, with physical norms. -/
structure Products (Ω : Polygon) (r A : ℝ) : Prop where
  /-- The full two-factor Leibniz inequality holds on rough fields. -/
  plane : WholeProducts r A
  /-- The actual zero extension is approximated by a smooth compact
  probability convolution, also after taking weak derivatives. -/
  extension : ∀ u ∈ dir Ω, u ∈ (sobolev Ω r).high.space → Mollified r (spread Ω Plane u)
  /-- The ordinary embedding has no boundary or divergence condition. -/
  embedding : ∃ C : ℝ, 0 < C ∧ ∀ u ∈ (sobolev Ω r).high.space,
    u ∈ Domain.bounded Ω ∧ normAt 0 u ≤ C*(sobolev Ω r).high.size u
  /-- Interpolation using the full intrinsic norm on the polygon. -/
  sup : ∀ u ∈ dir Ω, u ∈ (sobolev Ω r).high.space →
    normAt 0 u ≤ supCost r A*‖u‖^(1-1/(1+r))*((sobolev Ω r).high.size u)^(1/(1+r))
  /-- Only first derivatives and a supremum are charged to the advector. -/
  adv : ∀ u ∈ dir Ω, u ∈ (sobolev Ω r).high.space →
    ∀ v ∈ dir Ω, v ∈ (sobolev Ω r).high.space →
      advect Ω u v ∈ (sobolev Ω r).low.space ∧ (sobolev Ω r).low.size (advect Ω u v) ≤
        domainCost A*(normAt 0 u+‖grad Ω u‖)*(sobolev Ω r).high.size v

/-- Use the ordinary embedding on the polygon, the actual zero
extension and the whole-plane product theorem. No boundedness
hypothesis on either product factor is needed. -/
theorem ClassicalEstimates.products (p : ClassicalEstimates Ω κ r C)
    (h : FamilyBounds B κ β C M A) (hr : r ∈ Ioo (0:ℝ) (1/2))
    (hs : strong Ω ≤ bounded Ω) : Products Ω r A := by
  have ht : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
  have i := p.interpolation.no_slip p.poincare p.one h.higher ht hs
  have ext := plane_extension B p.plane p.zero (zero_le_one.trans p.one) h.lower
  have a := harmonic B p.plane p.bessel p.one h.plane hr hs p.interpolation p.rule
  obtain ⟨D,hD,bound⟩ := p.embedding
  exact ⟨whole_products B p.plane p.bessel p.rule p.one h.plane hr,
    fun _ hu hv => mollified_spread ht p.bessel (zero_le_one.trans p.one)
      (a.coordinates.extend i ext hr hu hv).1 (bound _ hv).1,
    ⟨D,hD,bound⟩,fun _ hu hv =>
    (a.coordinates.bounds i ext hr a.plane).sup _ hu (bound _ hv).1 hv,
    fun _ hu hv => a.domain i ext hr _ hu (bound _ hv).1 hv⟩

end CNSAV.Domain
