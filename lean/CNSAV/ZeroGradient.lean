import CNSAV.Balance
import CNSAV.PlaneProduct
import CNSAV.SolenoidalApprox

/-! Extension of Dirichlet fields at order 1+r and restriction of the
balanced embedding. Derivatives are extended component by component. -/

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

/-- Domain and whole-plane identifications for partial derivatives.
Y j is the jth Cartesian derivative of a velocity, as a vector field. -/
structure Cartesian (D : PlaneMaps R W M) (X : Fields W) (S : Sobolev W)
    (N : Bessel R) (Y : Fin 2 → W →ₗ[ℝ] W) (T U : ClassNorm R) (r A : ℝ) : Prop where
  /-- Zero extension preserves the mass. -/
  mass : ∀ z, ‖D.zero z‖=‖z‖
  /-- Zero extension preserves the essential supremum. -/
  sup : ∀ z ∈ X.bounded, N.lp 0 (D.zero z)=X.lp 0 z
  /-- The full first-order norm is unchanged by zero extension on H¹₀. -/
  trace : ∀ z ∈ X.dir, D.zero z ∈ D.first.space ∧ D.first.size (D.zero z)=S.first.size z
  /-- No boundary measure in the first derivatives of a zero-trace field. -/
  derivative : ∀ z ∈ X.dir, ∀ j, N.partialMap j (D.zero z)=D.zero (Y j z)
  /-- Restriction from the plane at order r. -/
  restrict : ∀ x ∈ T.space, D.cut x ∈ S.low.space ∧ S.low.size (D.cut x) ≤ A*T.size x
  /-- The domain norm controls the mass. -/
  lower : ∀ z ∈ S.high.space, ‖z‖ ≤ S.high.size z
  /-- Partial differentiation from order 1+r to order r. -/
  partials : ∀ z ∈ S.high.space, ∀ j,
    Y j z ∈ S.low.space ∧ S.low.size (Y j z) ≤ A*S.high.size z
  /-- The gradient magnitude is bounded by the sum of its two column norms. -/
  columns : ∀ z ∈ X.dir, (∀ j, Y j z ∈ S.low.space) →
    X.gp (1-r) z ≤ X.lp (1-r) (Y 0 z)+X.lp (1-r) (Y 1 z)
  /-- Whole-plane derivative characterization of H^(1+r). -/
  characterization : ∀ x ∈ D.first.space, (∀ j, N.partialMap j x ∈ T.space) →
    x ∈ U.space ∧ U.size x ≤ A*(‖x‖+T.size (N.partialMap 0 x)+T.size (N.partialMap 1 x))
  /-- Restriction of the two Cartesian products to the original domain. -/
  contraction : ∀ z ∈ X.bounded, ∀ w ∈ X.dir,
    D.cut (N.mul 0 (D.zero z) (N.partialMap 0 (D.zero w))+
      N.mul 1 (D.zero z) (N.partialMap 1 (D.zero w)))=X.adv z w

/-- Cost of extension of a no-slip H^(1+r) velocity. -/
noncomputable def traceCost (A : ℝ) := A*(1+2*A^2)

/-- Cost of the balanced supremum estimate on the polygon. -/
noncomputable def supCost (r A : ℝ) := 2*A*traceCost A^(1/(1+r))

/-- The two domain embeddings used for lifting and the RT correction. -/
structure DomainBounds (X : Fields W) (S : Sobolev W) (r A : ℝ) : Prop where
  /-- Multiplicative embedding to the supremum norm on the physical domain. -/
  sup : ∀ z ∈ X.dir, z ∈ X.bounded → z ∈ S.high.space →
    X.lp 0 z ≤ supCost r A*‖z‖^(1-1/(1+r))*S.high.size z^(1/(1+r))
  /-- Sobolev embedding of the gradient in L^(2/(1-r)). -/
  gradient : ∀ z ∈ X.dir, z ∈ S.high.space → X.gp (1-r) z ≤ 2*A^2*S.high.size z

variable (i : Interpolation X S r A) (c : Cartesian D X S N Y T U r A)
    (ext : Extension D S T r A) (hr : r ∈ Ioo (0:ℝ) (1/2))
    (p : PlaneNorms D N T U r A)
include c ext hr i

/-- Extend each Cartesian derivative in the subcritical range.
Vanishing trace is used before extension in H^r. -/
theorem Cartesian.extend_partial (hv : v ∈ X.dir) (hh : v ∈ S.high.space) (j : Fin 2) :
    N.partialMap j (D.zero v) ∈ T.space ∧
    T.size (N.partialMap j (D.zero v)) ≤ A^2*S.high.size v := by
  rw [c.derivative _ hv]
  obtain ⟨hd,he⟩ := c.partials _ hh j
  obtain ⟨hz,ht⟩ := ext.zero hr _ hd
  exact ⟨hz,(ht.trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans i.one))).trans_eq
    (by ring)⟩

/-- Combine the low-order extensions in the whole-plane
characterization by weak derivatives. -/
theorem Cartesian.extend (hv : v ∈ X.dir) (hh : v ∈ S.high.space) :
    D.zero v ∈ U.space ∧ U.size (D.zero v) ≤ traceCost A*S.high.size v := by
  have h := c.extend_partial i ext hr hv hh
  obtain ⟨hz,hb⟩ := c.characterization _ (c.trace _ hv).1 (fun j => (h j).1)
  rw [c.mass] at hb
  have he := add_le_add (add_le_add (c.lower _ hh) (h 0).2) (h 1).2
  exact ⟨hz,(hb.trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans i.one))).trans_eq
    (by unfold traceCost; ring)⟩

include p

/-- Domain embeddings from the whole-plane estimate and the
ordinary H^r embedding on the two Cartesian components. -/
theorem Cartesian.bounds : DomainBounds X S r A := by
  have ha := zero_lt_one.trans_le i.one
  constructor
  · intro z hz hb hh
    obtain ⟨hm,hc⟩ := c.extend i ext hr hz hh
    have h := p.balance hr hm
    rw [c.sup _ hb,c.mass] at h
    have hd := Real.rpow_le_rpow (U.nonneg _) hc
      (show 0 ≤ 1/(1+r) by have := hr.1; positivity)
    rw [Real.mul_rpow (by unfold traceCost; positivity) (S.high.nonneg _)] at hd
    exact (h.trans (mul_le_mul_of_nonneg_left hd (by positivity))).trans_eq
      (by unfold supCost; ring)
  · intro z hz hh
    have he (j : Fin 2) := (i.embedding _ (c.partials _ hh j).1).trans
      (mul_le_mul_of_nonneg_left (c.partials _ hh j).2 ha.le)
    linarith only [c.columns _ hz (fun j => (c.partials _ hh j).1),he 0,he 1]

end CNSAV.FEM
