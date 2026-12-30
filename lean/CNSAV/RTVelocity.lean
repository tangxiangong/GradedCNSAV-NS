import CNSAV.Advection

/-! Contractive, endpoint and finite-exponent estimates for the
projected convection operator and the RT advecting field. -/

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

/-- Mesh-independent two-dimensional Gagliardo–Nirenberg inequality
for the ordinary no-slip space, at the single exponent q=2/t. -/
def VelocityGN (X : Fields W) (t A : ℝ) :=
  ∀ v ∈ X.dir, X.lp t v ≤ A*‖v‖^t*(X.grad v)^(1-t)

/-- Fixed-order RT interpolation, mixed finite elements, and
geometric data for one mesh with a common constant A. -/
structure RTData (E : Pair F J ι) (Y : Pressures Q) (O : ScalarOps W Q)
    (K D : W →L[ℝ] W) (L : Coordinates W Q) (mesh : Triangulation Ω n h A)
    (e : Element) : Prop where
  /-- Continuous Stokes theory on the fixed polygon. -/
  elliptic : Elliptic F Y K A
  /-- Approximation, inf-sup and inverse estimates. -/
  mixed : MeshEstimates E Y h A
  /-- Physical trial spaces of the given element. -/
  spaces : Spaces E Y L mesh e
  /-- Cartesian representatives for fields and derivatives. -/
  coordinates : CoordinateRules Ω X L
  /-- Fixed-degree polynomial inverse inequalities. -/
  polynomial : PolynomialBounds mesh X L
  /-- Ordinary norm laws. -/
  norms : Lebesgue X
  /-- The actual L²-orthogonal RT projection. -/
  projection : RTProjection L mesh P D
  /-- Continuous Helmholtz characterization. -/
  tests : HelmholtzTests P Y O
  /-- Canonical elementwise Raviart–Thomas interpolation. -/
  interpolant : RTInterpolation F Y O L mesh

/-- Constant in the Gagliardo–Nirenberg bound for the projected field. -/
noncomputable def rtGN (t A : ℝ) := A+rtUniform A*A^t

/-- The correction coefficient is nonnegative for every admissible mesh. -/
theorem rtUniform_nonneg (ha : 0 < A) : 0 ≤ rtUniform A := by
  have := rtCost_pos ha
  unfold rtUniform
  positivity

variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]

variable (R : RTData E Y O K D L mesh e) (g : Galerkin X P D ι J G Z)
    (a : Advection X P)
include R

/-- The RT error bound for the given mesh, with the same constant
at both endpoints and every finite exponent. -/
theorem RTData.difference {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (v : V) :
    X.lp t (D (ι v)-ι v) ≤ rtUniform A*h^t*‖J.symm v‖ :=
  rt_difference R.elliptic R.mixed R.projection R.tests R.interpolant
    R.spaces R.coordinates R.polynomial R.norms v ht

/-- Decompose the projected field into the conforming function
and its piecewise polynomial correction. -/
theorem RTData.split {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (v : V) :
    X.lp t (D (ι v)) ≤ X.lp t (ι v)+rtUniform A*h^t*‖J.symm v‖ := by
  have h₁ := R.polynomial.bounded _ (R.spaces.cubic (E.member v))
  have h₂ := R.polynomial.bounded _ (R.spaces.correction R.coordinates R.projection (E.member v))
  have ht' := R.norms.add t ht _ h₁ _ h₂
  rw [add_sub_cancel] at ht'
  exact ht'.trans (add_le_add le_rfl (R.difference ht v))

/-- Apply an inverse inequality only to the h-weighted part of
the RT correction. The mass and gradient powers sum to one. -/
theorem RTData.gn {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (gn : VelocityGN X t C) (v : V) :
    X.lp t (D (ι v)) ≤ (C+rtUniform A*A^t)*‖v‖^t*‖J.symm v‖^(1-t) := by
  have ha := zero_lt_one.trans_le R.elliptic.one
  have hc := rtUniform_nonneg ha
  have h₁ := gn _ (E.conforming v)
  rw [E.grad,ι.norm_map] at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (mul_nonneg R.mixed.pos.le (norm_nonneg _))
        (R.mixed.inverse v) ht.1.le)
      (Real.rpow_nonneg (norm_nonneg (J.symm v)) (1-t))) hc
  rw [Real.mul_rpow R.mixed.pos.le (norm_nonneg _),Real.mul_rpow ha.le (norm_nonneg _),
    mul_assoc (h^t),← Real.rpow_add_of_nonneg (norm_nonneg _) ht.1.le
      (sub_nonneg.mpr ht.2.le),add_sub_cancel,Real.rpow_one] at h₂
  apply (R.split ⟨ht.1.le,ht.2.le⟩ v).trans
  linarith only [h₁,h₂]

omit R [CompleteSpace H] [CompleteSpace Q] [FiniteDimensional ℝ V] in
/-- Contractivity and the pointwise bound by the projected supremum. -/
theorem Galerkin.mass (g : Galerkin X P D ι J G Z) (a : Advection X P) (v w : V) :
    ‖G v w‖ ≤ Z v*‖J.symm w‖ := by
  rw [← g.load]
  have h₁ := a.mass _ (g.flux.bounded (ι v)) _ (g.dir w)
  rw [g.grad] at h₁
  exact ((project_mass ι _).trans h₁).trans (mul_le_mul_of_nonneg_right (g.sup v) (norm_nonneg _))

omit R [CompleteSpace Q] [FiniteDimensional ℝ V] in
/-- The negative norm bound before estimating the Lebesgue factors. -/
theorem Galerkin.negative (g : Galerkin X P D ι J G Z) (a : Advection X P)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (v w : V) :
    negativeNorm J (G v w) ≤ X.lp t (D (ι v))*X.lp (1-t) (ι w) := by
  apply negativeNorm_le_of_pairing J _ (mul_nonneg (X.lp_nonneg _ _) (X.lp_nonneg _ _))
  intro z
  rw [g.reverse a,abs_neg]
  have h₁ := a.test t ht _ (g.flux.bounded (ι v)) _ (g.dir z) _ (g.bounded w)
  rwa [g.grad,mul_right_comm] at h₁

include g a

omit [FiniteDimensional ℝ V] [CompleteSpace Q] in
/-- Both endpoint estimates after moving the derivative onto the
test, without an extra factor in the constants. -/
theorem RTData.endpoints (v w : V) :
    negativeNorm J (G v w) ≤ min (‖v‖*X.lp 0 (ι w)) (X.lp 0 (D (ι v))*‖w‖) := by
  have h₁ := g.negative a (left_mem_Icc.mpr zero_le_one) v w
  have h₂ := g.negative a (right_mem_Icc.mpr zero_le_one) v w
  rw [sub_zero,R.norms.mass,ι.norm_map] at h₁
  rw [sub_self,R.norms.mass] at h₂
  exact le_min (h₂.trans (mul_le_mul_of_nonneg_right
    ((g.flux.mass _).trans_eq (ι.norm_map _)) (X.lp_nonneg _ _))) h₁

/-- The squared weak product estimate follows from the exponent four
with a constant independent of the mesh size. -/
theorem RTData.weak (gn : VelocityGN X (1/2) A) (v w : V) :
    negativeNorm J (G v w)^2 ≤ (rtGN (1/2) A*A)^2*‖v‖*‖J.symm v‖*‖w‖*‖J.symm w‖ := by
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have h₁ := R.gn ht gn v
  change _ ≤ rtGN (1/2) A*‖v‖^(1/2:ℝ)*‖J.symm v‖^(1-(1/2:ℝ)) at h₁
  have h₂ := gn _ (E.conforming w)
  have h₃ := g.negative a ⟨ht.1.le,ht.2.le⟩ v w
  rw [ι.norm_map,E.grad] at h₂
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at h₁ h₂ h₃
  have ht' := h₃.trans (mul_le_mul h₁ h₂ (X.lp_nonneg _ _) ((X.lp_nonneg _ _).trans h₁))
  have he := pow_le_pow_left₀ (show 0 ≤ negativeNorm J (G v w) from norm_nonneg _) ht' 2
  simp only [mul_pow,← Real.sqrt_eq_rpow,Real.sq_sqrt (norm_nonneg _)] at he
  exact he.trans_eq (by ring)

end CNSAV.FEM
