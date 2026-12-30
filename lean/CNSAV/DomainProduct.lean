import CNSAV.ZeroGradient

/-! Bound for the ordinary advective product in H^r(Ω). No
finite element space or discrete projection enters the estimate. -/

namespace CNSAV.FEM
open Set Filter Scale Spatial
open scoped Topology

variable {R W M : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Ω : Polygon} {B : Radii Ω} {d A r : ℝ} {X : Fields W} {P : W →L[ℝ] W}
variable {D : PlaneMaps R W M} {Z : Submodule ℝ W}
variable {T U : ClassNorm R} {S : Sobolev W}
variable {N : Bessel R} {Y : Fin 2 → W →ₗ[ℝ] W} {u v : W}

/-- Cost of a single Cartesian product in the plane. -/
noncomputable def columnCost (A : ℝ) := A^3*(A^2+A^5)

/-- Cost for two columns and restriction. -/
noncomputable def domainCost (A : ℝ) := 2*A*columnCost A

/-- Product estimate on actual zero-trace fields of order 1+r.
Only the lower norms of the first field appear on the right. -/
def DomainProduct (X : Fields W) (S : Sobolev W) (A : ℝ) :=
  ∀ z ∈ X.dir, z ∈ X.bounded → z ∈ S.high.space →
    ∀ w ∈ X.dir, w ∈ S.high.space →
    X.adv z w ∈ S.low.space ∧ S.low.size (X.adv z w) ≤
      domainCost A*(X.lp 0 z+X.grad z)*S.high.size w

/-- Classical whole-plane inputs for the multiplication argument.
The only external product theorem refers to smooth functions. -/
structure Harmonic (D : PlaneMaps R W M) (X : Fields W) (S : Sobolev W)
    (N : Bessel R) (Y : Fin 2 → W →ₗ[ℝ] W) (T U : ClassNorm R) (r A : ℝ) : Prop where
  /-- Cartesian derivative and restriction identities. -/
  coordinates : Cartesian D X S N Y T U r A
  /-- Whole-plane embeddings, scaling and elementary norm relations. -/
  plane : PlaneNorms D N T U r A
  /-- Grafakos–Oh for the smooth functions. -/
  rule : SmoothLeibniz N D.smooth r A
  /-- Density in H^r. -/
  low : Core T D.smooth
  /-- Density in H^(1+r). -/
  high : Core U D.smooth
  /-- Ball closedness for H^r in L². -/
  closed : ClosedBalls T

variable (i : Interpolation X S r A) (a : Harmonic D X S N Y T U r A)
    (ext : Extension D S T r A) (hr : r ∈ Ioo (0:ℝ) (1/2))
include i a ext hr

/-- Apply the smooth approximation argument to a zero extension
and one weak derivative of a second zero extension. -/
theorem Harmonic.column (hu : u ∈ X.dir) (hb : u ∈ X.bounded) (hs : u ∈ S.high.space)
    (hv : v ∈ X.dir) (hh : v ∈ S.high.space) (j : Fin 2) :
    let y := N.mul j (D.zero u) (N.partialMap j (D.zero v))
    y ∈ T.space ∧ T.size y ≤ columnCost A*(X.lp 0 u+X.grad u)*S.high.size v := by
  intro y
  have ha := zero_lt_one.trans_le i.one
  have hc := a.coordinates
  obtain ⟨hz,ht⟩ := hc.extend_partial i ext hr hv hh j
  obtain ⟨hm,he⟩ := a.plane.multiply hr a.rule a.low a.high a.closed
    (hc.extend i ext hr hu hs).1 hz j
  rw [hc.sup _ hb,(hc.trace _ hu).2] at he
  have h₁ := X.lp_nonneg 0 u
  have h₂ := X.grad_nonneg u
  have h₃ := S.high.nonneg v
  have h₄ := T.nonneg (N.partialMap j (D.zero v))
  have h₅ := (i.first _ hu).2
  have h₆ := S.first.nonneg u
  refine ⟨hm,he.trans ?_⟩
  have h : A^3*(X.lp 0 u*T.size (N.partialMap j (D.zero v))+
      A*S.first.size u*(A*T.size (N.partialMap j (D.zero v)))) ≤
      A^3*(X.lp 0 u*(A^2*S.high.size v)+A*(A*X.grad u)*(A*(A^2*S.high.size v))) := by
    gcongr
  apply h.trans
  unfold columnCost
  linarith only [show 0 ≤ A^5*X.grad u*S.high.size v by positivity,
    show 0 ≤ A^8*X.lp 0 u*S.high.size v by positivity]

/-- Sum the two partial products in the plane, then restrict once.
This proves the domain multiplication bound used in Section 3. -/
theorem Harmonic.domain : DomainProduct X S A := by
  intro u hu hb hs v hv hh
  have h := a.column i ext hr hu hb hs hv hh
  have c := a.coordinates
  obtain ⟨hm,he⟩ := c.restrict _ (T.space.add_mem (h 0).1 (h 1).1)
  rw [c.contraction _ hb _ hv] at hm he
  have hp := (T.add _ (h 0).1 _ (h 1).1).trans (add_le_add (h 0).2 (h 1).2)
  exact ⟨hm,(he.trans (mul_le_mul_of_nonneg_left hp (zero_le_one.trans i.one))).trans_eq
    (by unfold domainCost; ring)⟩

end CNSAV.FEM
