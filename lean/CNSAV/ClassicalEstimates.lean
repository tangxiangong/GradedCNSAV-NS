import CNSAV.ExternalResults
import CNSAV.FractionalAssembly
import CNSAV.ConvexMean

/-! Application of the classical results at the admissible orders, with a single uniform majorant. -/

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

/-- Classical fixed-domain and shape-family estimates at an
admissible fractional order. The coefficient is a common upper bound.
In particular none of the fields concerns a discrete Stokes power,
solution of a time scheme or evolution error. -/
structure ClassicalEstimates (Ω : Polygon) (κ r C : ℝ) : Prop where
  /-- Normalization of the common bound. -/
  one : 1 ≤ C
  /-- The reference shape bound can also be included. -/
  shape : κ ≤ C
  /-- Dirichlet regularity for scalar Poisson. -/
  poisson : DirichletPoisson Ω C
  /-- Regularity of the mixed Stokes problem on the convex polygon. -/
  stokes : StokesRegularity Ω C
  /-- Ordinary interpolation and embedding at the fractional order. -/
  interpolation : OrdinaryInterpolation Ω r C
  /-- Ordinary interpolation and embedding at the complementary order. -/
  complement : OrdinaryInterpolation Ω (1-r) C
  /-- Unrestricted embedding on this polygon at the selected order. -/
  embedding : ∃ D : ℝ, 0 < D ∧ ∀ u ∈ (sobolev Ω r).high.space,
    u ∈ Domain.bounded Ω ∧ normAt 0 u ≤ D*(sobolev Ω r).high.size u
  /-- Full-space Sobolev statements. -/
  plane : OrdinaryPlane r C
  /-- Bessel potential equivalence and the finite-exponent embedding. -/
  bessel : SmoothPotential r C
  /-- The smooth scalar Kato–Ponce theorem. -/
  rule : GrafakosOh r C
  /-- Subcritical zero extension without a trace condition. -/
  zero : ZeroExtension Ω r C
  /-- Ordinary extension of a vector on the reference triangle. -/
  vector : ReferenceExtension Plane r C
  /-- Ordinary extension of a tensor on the reference triangle. -/
  tensor : ReferenceExtension Tensor r C
  /-- Velocity interpolation in L⁴. -/
  four : Gagliardo Ω (1/2) C
  /-- Velocity interpolation in the finite exponent 2/r. -/
  finite : Gagliardo Ω r C
  /-- Nodal, Scott–Zhang and canonical RT approximation. -/
  element : ElementTheory Ω κ C

/-- Select one majorant after instantiating the independent results.
The interval checks cover the complementary and critical orders.
The velocity estimates are consequences of interpolation. -/
theorem Literature.estimates (lit : ClassicalResults Ω) (hκ : 1 ≤ κ) (r : ℝ)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) : ∃ C, ClassicalEstimates Ω κ r C := by
  have ht : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
  obtain ⟨P,p⟩ := lit.poisson
  obtain ⟨F,f⟩ := lit.stokes
  obtain ⟨I,hi,i⟩ := lit.interpolation r ht
  obtain ⟨J,hj,j⟩ := lit.interpolation (1-r) ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have embed := lit.bounded r hr.1
  rw [positiveOrder_high Ω ht] at embed
  obtain ⟨L,hl,l⟩ := lit.plane r ht
  obtain ⟨D,b⟩ := lit.potential r ht
  obtain ⟨R,g⟩ := lit.rule r hr
  obtain ⟨Z,z⟩ := lit.extension r hr
  obtain ⟨V,v⟩ := lit.vector r hr
  obtain ⟨Y,y⟩ := lit.tensor r hr
  obtain ⟨U,w⟩ := lit.gagliardo (1/2) ⟨by norm_num,by norm_num⟩
  obtain ⟨N,a⟩ := lit.gagliardo r ht
  obtain ⟨E,he,e⟩ := lit.element κ hκ
  suffices ∀ᶠ C in atTop, ClassicalEstimates Ω κ r C from this.exists
  filter_upwards [eventually_ge_atTop P,eventually_ge_atTop F,eventually_ge_atTop I,
    eventually_ge_atTop J,eventually_ge_atTop L,eventually_ge_atTop D,eventually_ge_atTop R,
    eventually_ge_atTop Z,eventually_ge_atTop V,eventually_ge_atTop Y,eventually_ge_atTop U,
    eventually_ge_atTop N,eventually_ge_atTop E]
    with C hP hF hI hJ hL hD hR hZ hV hY hU hN hE
  exact ⟨hi.trans hI,he.trans hE,p.enlarge hP,f.enlarge hF,
    i.enlarge (zero_le_one.trans hi) hI,j.enlarge (zero_le_one.trans hj) hJ,
    embed,l.enlarge (zero_le_one.trans hl) hL,b.enlarge hD,g.enlarge hR,z.enlarge hZ,
    enlarge_reference v hV,enlarge_reference y hY,w.enlarge hU,a.enlarge hN,
    e.enlarge he (hκ.trans he) hE⟩

/-- The velocity Poincaré constant comes from the same scalar
Dirichlet regularity used for the stream problem. -/
theorem ClassicalEstimates.poincare (a : ClassicalEstimates Ω κ r C) :
    Poincare Ω C := a.poisson.velocity (zero_le_one.trans a.one)

variable (a : ClassicalEstimates Ω κ r C) (b : FamilyBounds B κ β C M A)
include a b

/-- All physical no-slip and pressure normalizations enter with the
same family constant. -/
theorem ClassicalEstimates.poincare_bound : Poincare Ω A :=
  fun _ hv => (a.poincare _ hv).trans (mul_le_mul_of_nonneg_right b.lower (norm_nonneg _))

/-- Construct the polygon part of the spatial proof. The weak
gradient, the plane maps and the compact core are all fixed here. -/
theorem ClassicalEstimates.polygon (hr : r ∈ Ioo (0:ℝ) (1/2))
    (hs : strong Ω ≤ bounded Ω) :
    PolygonAnalysis (forms hs) (operators Ω) (sobolev Ω r) (planeMaps B) B (core Ω Plane) r A := by
  have hd := trace_density Ω
  have hm : MeanPoincare Ω A := mean_poincare b.mean
  exact ⟨dilations B,convolution B hs b.kernel b.radius,support_rules B hd,core_strong Ω,
    stream hd (a.poisson.enlarge b.lower) (potential Ω) hm (a.one.trans b.lower) hs _ _,
    _,_,_,_,plane_extension B a.plane a.zero (zero_le_one.trans a.one) b.lower,
    harmonic B a.plane a.bessel a.one b.plane hr hs a.interpolation a.rule⟩

end CNSAV.Domain
