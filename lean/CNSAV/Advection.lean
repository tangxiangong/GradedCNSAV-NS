import CNSAV.RTBounds
import CNSAV.SpatialRate

/-! The actual Galerkin load and the joint supremum and gradient norm.
Only ordinary field operations enter the construction. -/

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
open Set MeasureTheory Filter Scale Paper LocalLoad
variable {Ω : Polygon} {n k : ℕ} {mesh : Triangulation Ω n h A}
    {F : Forms X P M Q} {E : Pair F J ι} {Y : Pressures Q} {D : W →L[ℝ] W}
variable {e : Element} {L : Coordinates W Q} {u v w : W}
variable {S : Sobolev W} {r : ℝ} {B : W → ℝ}
variable {O : ScalarOps W Q} {G : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}

/-- Bilinearity on bounded advectors and Dirichlet velocities, the
three elementary Hölder bounds and weak integration by parts.
The index t in (0,1) is twice the reciprocal Lebesgue exponent. -/
structure Advection (X : Fields W) (P : W →L[ℝ] W) : Prop where
  /-- Linearization on the subspaces where the product belongs to L². -/
  bilinear : ∃ f : X.bounded →ₗ[ℝ] X.dir →ₗ[ℝ] W,
    ∀ x y, f x y=X.adv x y
  /-- Hölder at the endpoint with bounded advector. -/
  mass : ∀ u ∈ X.bounded, ∀ v ∈ X.dir, ‖X.adv u v‖ ≤ X.lp 0 u*X.grad v
  /-- Hölder at complementary finite exponents. -/
  finite : ∀ t ∈ Ioo (0:ℝ) 1, ∀ u ∈ X.bounded, ∀ v ∈ X.dir,
    v ∈ X.gfinite (1-t) →
    ‖X.adv u v‖ ≤ X.lp t u*X.gp (1-t) v
  /-- Hölder with the gradient in L², including a bounded test. -/
  test : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ X.bounded, ∀ v ∈ X.dir, ∀ w ∈ X.bounded,
    |⟪X.adv u v,w⟫| ≤ X.lp t u*X.grad v*X.lp (1-t) w
  /-- Hölder with a mass advector and a finite-exponent test. -/
  dual : ∀ t ∈ Ioo (0:ℝ) 1, ∀ u ∈ X.bounded, ∀ v ∈ X.dir,
    v ∈ X.gfinite (1-t) → ∀ w ∈ X.bounded,
    |⟪X.adv u v,w⟫| ≤ ‖u‖*X.gp (1-t) v*X.lp t w
  /-- Hölder with advector and test in L² for a bounded gradient. -/
  strong : ∀ u ∈ X.bounded, ∀ v ∈ X.dir, v ∈ X.gfinite 0 →
    ∀ w, |⟪X.adv u v,w⟫| ≤ ‖u‖*X.gp 0 v*‖w‖
  /-- Integration by parts in the absence of normal flux and divergence. -/
  skew : ∀ u ∈ X.bounded, P u=u → ∀ v ∈ X.dir, ∀ w ∈ X.dir,
    ⟪X.adv u v,w⟫= -⟪X.adv u w,v⟫

variable [CompleteSpace W] [CompleteSpace V]

/-- Definition of the projected discrete load and of the auxiliary
seminorm, with boundedness of the two advectors. -/
structure Galerkin (X : Fields W) (P D : W →L[ℝ] W) (ι : V →ₗᵢ[ℝ] W) (J : H ≃L[ℝ] V)
    (G : V →L[ℝ] V →L[ℝ] V) (Z : Seminorm ℝ V) :
    Prop extends Realization X D ι J G Z where
  /-- Exact solenoidality and contractivity of the RT projection. -/
  flux : Flux X P D
  /-- A discrete velocity is piecewise bounded. -/
  bounded : ∀ v, ι v ∈ X.bounded
  /-- Sum of the supremum norms and the Dirichlet norm. -/
  joint : ∀ v, Z v=X.lp 0 (ι v)+X.lp 0 (D (ι v))+‖J.symm v‖

/-- Construct the finite-dimensional bilinear load and the joint norm
for either mixed element. The field product is used only on its domain. -/
theorem Spaces.galerkin [FiniteDimensional ℝ V] (s : Spaces E Y L mesh e)
    (p : PolynomialBounds mesh X L) (rt : RTProjection L mesh P D)
    (l : Lebesgue X) (a : Advection X P) :
    ∃ G Z, Galerkin X P D ι J G Z := by
  obtain ⟨f,hf⟩ := a.bilinear
  have d := rt.flux p.bounded
  have b : ∀ v, ι v ∈ X.bounded := fun v => p.bounded _ (s.cubic (E.member v))
  let x := (D.toLinearMap.comp ι.toLinearMap).codRestrict X.bounded (fun v => d.bounded (ι v))
  let y := ι.toLinearMap.codRestrict X.dir E.conforming
  let g := LinearMap.mk₂ ℝ (fun v w => project ι (f (x v) (y w)))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  let G : V →L[ℝ] V →L[ℝ] V :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp g)
  let Z : Seminorm ℝ V := Seminorm.of (fun v => X.lp 0 (ι v)+X.lp 0 (D (ι v))+‖J.symm v‖)
    (by
      intro v w
      simp only [map_add]
      linarith only [X.sup_add _ (b v) _ (b w),
        X.sup_add _ (d.bounded (ι v)) _ (d.bounded (ι w)),norm_add_le (J.symm v) (J.symm w)])
    (by
      intro c v
      simp only [map_smul]
      rw [l.smul _ (b v),l.smul _ (d.bounded _),norm_smul]
      ring)
  refine ⟨G,Z,⟨⟨E.conforming,E.grad,?_,?_⟩,d,b,fun _ => rfl⟩⟩
  · intro v w
    change _=project ι (f (x v) (y w))
    rw [hf]
    rfl
  · intro v
    exact (le_add_of_nonneg_left (X.lp_nonneg _ _)).trans (le_add_of_nonneg_right (norm_nonneg _))

variable (g : Galerkin X P D ι J G Z)
include g

/-- The first supremum norm is controlled by the joint seminorm. -/
theorem Galerkin.first (v : V) : X.lp 0 (ι v) ≤ Z v := by
  rw [g.joint]
  exact (le_add_of_nonneg_right (X.lp_nonneg _ _)).trans (le_add_of_nonneg_right (norm_nonneg _))

/-- The gradient is controlled by the joint seminorm. -/
theorem Galerkin.gradient (v : V) : ‖J.symm v‖ ≤ Z v := by
  rw [g.joint]
  exact le_add_of_nonneg_left (add_nonneg (X.lp_nonneg _ _) (X.lp_nonneg _ _))

/-- Transfer the derivative to the second slot of the inner product. -/
theorem Galerkin.reverse (a : Advection X P) (v w z : V) :
    ⟪G v w,z⟫= -⟪X.adv (D (ι v)) (ι z),ι w⟫ := by
  rw [← g.load,project_test]
  exact a.skew _ (g.flux.bounded _) (g.flux.solenoidal _) _ (g.dir _) _ (g.dir _)

end CNSAV.FEM
