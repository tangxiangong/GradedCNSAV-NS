import CNSAV.FractionalAssembly

/-! A uniform gradient supremum estimate for the mass projection of
a fixed smooth test. Inverse estimates are applied only to differences
of discrete velocities, before imposing the pressure constraint. -/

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
variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {rad : Radii Ω} {maps : PlaneMaps R W M} {tests : Submodule ℝ W}

/-- Standard P₁ interpolation on smooth test functions and the
triangle inequality in the W^(1,∞) seminorm. The approximant lies
in the unconstrained affine space. -/
structure TestInterpolation (X : Fields W) (L : Coordinates W Q)
    (mesh : Triangulation Ω n h A) (tests : Submodule ℝ W) : Prop where
  /-- Nodal piecewise affine interpolant and its two ordinary estimates. -/
  nodal : ∀ z ∈ tests, ∃ y ∈ X.dir, PiecePoly mesh 1 (L.value y) ∧
    X.grad (y-z) ≤ A*h*X.hess z ∧ X.gp 0 y ≤ A*X.gp 0 z
  /-- Triangle inequality for the essential supremum of the gradient. -/
  sub : ∀ y ∈ X.gfinite 0, ∀ v ∈ X.gfinite 0, X.gp 0 (y-v) ≤ X.gp 0 y+X.gp 0 v

/-- Coefficient on a fixed test in the mass × mass pairing.
It is chosen without any triangulation. -/
noncomputable def testGradient (X : Fields W) (A : ℝ) (z : W) :=
  A*X.gp 0 z+A*(A+projectionCost A)*X.hess z


variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]

variable (m : MeshAnalysis E Y O K D L mesh e S B r)
    (p : PolygonAnalysis F O S maps rad tests r A)
    (g : Galerkin X P D ι J G Z) (pa : PotentialApprox E O h A)
variable (j : TestInterpolation X L mesh tests) {z : W}
include m p j

/-- Control the W^(1,∞) seminorm of the mass projection of a
smooth solenoidal test. The factor h from the gradient error pays
exactly for the two-dimensional inverse estimate. -/
theorem MeshAnalysis.projected_gradient (hz : z ∈ tests) (hs : P z=z) :
    X.gp 0 (ι (project ι z)) ≤ testGradient X A z := by
  have ha := zero_lt_one.trans_le m.elliptic.one
  have ht := m.mixed.pos
  obtain ⟨y,hy,hp,he,hb⟩ := j.nodal _ hz
  have hm := m.spaces.affine hy hp
  let v := ι (project ι z)
  have hv : v ∈ E.vel := E.member _
  have hd := E.vel.sub_mem hm hv
  have h₁ := projection_strong m.elliptic m.mixed (p.regular hz) hs
  have h₂ : X.grad (z-v) ≤ projectionCost A*h*X.hess z := by
    apply le_of_mul_le_mul_left _ ht
    change h*X.grad (z-ambient ι z) ≤ _
    linarith only [h₁,norm_nonneg (z-ambient ι z)]
  have h₃ := X.grad_add _ (X.dir.sub_mem hy (X.regular (p.regular hz))) _
    (X.dir.sub_mem (X.regular (p.regular hz)) (E.dir hv))
  rw [sub_add_sub_cancel] at h₃
  have h₄ := m.polynomial.derivative _ (E.dir hd) (m.spaces.cubic hd)
  have h₅ : X.gp 0 (y-v) ≤ A*(A+projectionCost A)*X.hess z := by
    apply le_of_mul_le_mul_left _ ht
    exact (h₄.trans (mul_le_mul_of_nonneg_left (h₃.trans (add_le_add he h₂)) ha.le)).trans_eq
      (by ring)
  have finite {w : W} (hw : w ∈ E.vel) :=
    m.polynomial.gradients _ (E.dir hw) (m.spaces.cubic hw) _ (left_mem_Icc.mpr zero_le_one)
  have hh := j.sub _ (finite hm) _ (finite hd)
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add hb h₅)

include g

/-- Move the derivative onto the projected smooth test, then use
contractivity on the first slot. This applies even to the initial
velocity, which is assumed only in the mass space. -/
theorem MeshAnalysis.test_pair (hz : z ∈ tests) (hs : P z=z) (v w : V) :
    |⟪G v w,project ι z⟫| ≤ testGradient X A z*‖v‖*‖w‖ := by
  rw [g.reverse m.adv,abs_neg]
  have h₁ := m.adv.strong _ (g.flux.bounded (ι v)) _ (g.dir (project ι z))
    (m.finiteGradient _ (left_mem_Icc.mpr zero_le_one)) (ι w)
  rw [ι.norm_map] at h₁
  have h₂ := (g.flux.mass (ι v)).trans_eq (ι.norm_map _)
  have h₃ := mul_le_mul h₂ (m.projected_gradient p j hz hs) (X.gp_nonneg _ _) (norm_nonneg _)
  rw [mul_comm (testGradient X A z)]
  exact h₁.trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _))

end CNSAV.FEM
