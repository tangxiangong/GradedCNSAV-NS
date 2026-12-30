import CNSAV.RTMoments
import CNSAV.LiftEmbedding

/-! Uniform RT estimates for velocities which satisfy only the mixed
finite element divergence constraint. All inverse estimates are
applied to fixed-degree polynomials. -/

namespace CNSAV.FEM
open Spatial
open scoped RealInnerProductSpace

variable {W M Q H V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Fields W} {K P : W →L[ℝ] W} {J : H ≃L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
    {C A h : ℝ}
open Set MeasureTheory Filter
variable {Ω : Polygon} {n k : ℕ} {mesh : Triangulation Ω n h A}
    {F : Forms X P M Q} {E : Pair F J ι} {Y : Pressures Q} {D : W →L[ℝ] W}
variable {e : Element} {L : Coordinates W Q} {u v w : W}
variable {S : Sobolev W} {r : ℝ} {B : W → ℝ}
variable {O : ScalarOps W Q}

/-- Standard measure-space norm laws and interpolation between mass
and the essential supremum on bounded functions. -/
structure Lebesgue (X : Fields W) : Prop where
  /-- Scalar homogeneity of the essential supremum. -/
  smul : ∀ v ∈ X.bounded, ∀ a : ℝ, X.lp 0 (a • v)=‖a‖*X.lp 0 v
  /-- Triangle inequality at a finite exponent or the supremum. -/
  add : ∀ t ∈ Icc (0:ℝ) 1, ∀ v ∈ X.bounded, ∀ w ∈ X.bounded,
    X.lp t (v+w) ≤ X.lp t v+X.lp t w
  /-- Interpolation between L² and the supremum. -/
  interpolate : ∀ v ∈ X.bounded, ∀ t ∈ Ioo (0:ℝ) 1, X.lp t v ≤ ‖v‖^t*(X.lp 0 v)^(1-t)
  /-- The endpoint t=1 represents the ordinary L² norm. -/
  mass : ∀ v, X.lp 1 v=‖v‖

/-- Ordinary fixed-degree polynomial inverse inequalities, with the
two-dimensional scaling of the supremum norm. -/
structure PolynomialBounds (mesh : Triangulation Ω n h A) (X : Fields W)
    (L : Coordinates W Q) : Prop where
  /-- Each piecewise polynomial is essentially bounded. -/
  bounded : ∀ v, PiecePoly mesh 3 (L.value v) → v ∈ X.bounded
  /-- L² to supremum inverse inequality. -/
  inverse : ∀ v, PiecePoly mesh 3 (L.value v) → h*X.lp 0 v ≤ A*‖v‖
  /-- Finite piecewise gradients for a conforming polynomial. -/
  gradients : ∀ v ∈ X.dir, PiecePoly mesh 3 (L.value v) →
    ∀ t ∈ Icc (0:ℝ) 1, v ∈ X.gfinite t
  /-- Same estimate applied to the elementwise gradient. -/
  derivative : ∀ v ∈ X.dir, PiecePoly mesh 3 (L.value v) → h*X.gp 0 v ≤ A*X.grad v

/-- Cost of first-order RT approximation in mass on the discrete
kernel. Only the domain and mixed constants appear. -/
noncomputable def rtCost (A : ℝ) := A*liftCost A+gapCost A*A

/-- Positivity of the RT approximation coefficient. -/
theorem rtCost_pos (ha : 0 < A) : 0 < rtCost A := by
  have := gapCost_pos ha
  unfold rtCost liftCost
  positivity

/-- L^q interpolation in dimension two for every 2 ≤ q ≤ ∞, with
the parameter t=2/q. -/
theorem Lebesgue.scaled (l : Lebesgue X) {y : W} {t R G : ℝ}
    (hy : y ∈ X.bounded) (ht : t ∈ Icc (0:ℝ) 1) (hh : 0 < h) (hr : 1 ≤ R)
    (hg : 0 ≤ G) (hm : ‖y‖ ≤ R*h*G) (hs : X.lp 0 y ≤ R*G) :
    X.lp t y ≤ R*h^t*G := by
  rcases ht.1.eq_or_lt with he|hp
  · rw [← he,Real.rpow_zero,mul_one]
    exact hs
  rcases ht.2.eq_or_lt with he|hq
  · rw [he,l.mass,Real.rpow_one]
    exact hm
  have hb : ‖y‖ ≤ h*(R*G) := hm.trans_eq (by ring)
  apply (l.interpolate _ hy t ⟨hp,hq⟩).trans
  have hc := mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hb hp.le)
    (Real.rpow_le_rpow (X.lp_nonneg _ _) hs (sub_nonneg.mpr hq.le))
    (by have := X.lp_nonneg 0 y; positivity) (by positivity)
  apply hc.trans_eq
  rw [Real.mul_rpow hh.le (by positivity),mul_assoc,← Real.rpow_add_of_nonneg (by positivity)
    hp.le (sub_nonneg.mpr hq.le),add_sub_cancel,Real.rpow_one]
  ring

variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]
variable (a : Elliptic F Y K A) (m : MeshEstimates E Y h A)
    (rt : RTProjection L mesh P D) (helm : HelmholtzTests P Y O)
    (interp : RTInterpolation F Y O L mesh)

include a m rt helm interp

/-- Apply the RT interpolator to the continuous lift. No solenoidality
assumption is made on the embedded discrete input. -/
theorem rt_mass (v : V) : ‖D (ι v)-ι v‖ ≤ rtCost A*h*‖J.symm v‖ := by
  let z := lifting K J ι v
  obtain ⟨hz,hs,_⟩ := lift_strong (J := J) (ι := ι) a v
  obtain ⟨y,hy⟩ := interp z hz
  have h₁ := rt.best (ι v) hy.shape (hy.solenoidal helm (X.regular hz) hs)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (ι v) z y
  rw [norm_sub_rev (ι v) z] at h₂
  have ha := a.one
  have ht := m.pos
  have hp := hy.first.trans (mul_le_mul_of_nonneg_left (lift_first a m v) (by positivity))
  rw [norm_sub_rev]
  exact ((h₁.trans h₂).trans (add_le_add (lift_mass a m v) hp)).trans_eq (by unfold rtCost; ring)

/-- Common constant for the projected velocity difference at all q. -/
noncomputable def rtUniform (A : ℝ) := 1+A*rtCost A

/-- The RT projection differs from the discrete velocity in L^q by
a factor h^(2/q) times the velocity gradient. -/
theorem rt_difference (s : Spaces E Y L mesh e) (b : CoordinateRules Ω X L)
    (p : PolynomialBounds mesh X L) (l : Lebesgue X) (v : V)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    X.lp t (D (ι v)-ι v) ≤ rtUniform A*h^t*‖J.symm v‖ := by
  have ha := a.one
  have hc := rtCost_pos (zero_lt_one.trans_le ha)
  have hh := m.pos
  have h₀ := s.correction b rt (E.member v)
  have he := rt_mass a m rt helm interp v
  have hm : rtCost A ≤ rtUniform A := by
    unfold rtUniform
    linarith only [le_mul_of_one_le_left hc.le ha]
  refine l.scaled (p.bounded _ h₀) ht hh (by unfold rtUniform; exact le_add_of_nonneg_right (by positivity)) (norm_nonneg _) (he.trans (by gcongr)) ?_
  apply le_of_mul_le_mul_left _ hh
  have h₁ := (p.inverse _ h₀).trans (mul_le_mul_of_nonneg_left he (zero_le_one.trans ha))
  unfold rtUniform
  linarith only [h₁,mul_nonneg hh.le (norm_nonneg (J.symm v))]

end CNSAV.FEM
