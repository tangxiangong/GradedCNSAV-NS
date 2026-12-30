import CNSAV.Polygon
import CNSAV.SobolevCouples

/-! Restriction and dilation on all of the plane. The displacement
estimate on the bounded domain follows by the mean value theorem for
smooth data, then by approximation in H¹. -/

namespace CNSAV.FEM
open Set Filter Scale Spatial
open scoped Topology

variable {R W M : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Ω : Polygon} {B : Radii Ω} {d A r : ℝ} {X : Fields W} {P : W →L[ℝ] W}

/-- Whole-plane and restricted fields. R is the mass space on the
plane and M the tensor mass space on the physical domain. -/
structure PlaneMaps (R W M : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [NormedSpace ℝ M] where
  /-- Whole-plane H¹ space. -/
  first : ClassNorm R
  /-- Smooth compactly supported functions on the plane. -/
  smooth : Submodule ℝ R
  /-- Distributionally solenoidal fields on the plane. -/
  free : Submodule ℝ R
  /-- Closed essential support. -/
  supp : R → Set Plane
  /-- Zero extension. -/
  zero : W →L[ℝ] R
  /-- Restriction to the physical domain. -/
  cut : R →L[ℝ] W
  /-- Dilation by the spatial factor 1-d. -/
  dilate : ℝ → R →L[ℝ] R
  /-- Convolution with the smooth probability density at radius ad. -/
  moll : ℝ → R →L[ℝ] R
  /-- Pullback from the plane to the domain under expansion by a factor s. -/
  pull : ℝ → R →L[ℝ] W
  /-- Gradient evaluated at the expanded argument. -/
  tensor : ℝ → R →ₗ[ℝ] M
  /-- Application of a tensor to the radius vector from the center. -/
  radial : M →L[ℝ] W

variable {D : PlaneMaps R W M}

/-- Whole-plane changes of variables, differentiation of smooth fields
and the usual compactly supported approximation in H¹. -/
structure Dilations (D : PlaneMaps R W M) (B : Radii Ω) : Prop where
  /-- Restriction undoes the extension. -/
  left : ∀ z, D.cut (D.zero z)=z
  /-- Mass contraction of restriction. -/
  mass : ∀ w, ‖D.cut w‖ ≤ ‖w‖
  /-- Lower endpoint of the scale segment. -/
  start : ∀ w, D.pull 1 w=D.cut w
  /-- Upper endpoint of the scale segment. -/
  finish : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w, D.pull ((1-d)⁻¹) w=D.cut (D.dilate d w)
  /-- Differentiation of the standard smooth pullback. -/
  derivative : ∀ w ∈ D.smooth, ∀ s : ℝ, 0 < s →
    HasDerivAt (fun t => D.pull t w) (D.radial (D.tensor s w)) s
  /-- Cauchy–Schwarz and the outer radius. -/
  radius : ∀ g, ‖D.radial g‖ ≤ B.b*‖g‖
  /-- The affine change of variables for the gradient tensor. -/
  change : ∀ w ∈ D.first.space, ∀ s : ℝ, 0 < s → 1 ≤ s^2 →
    ‖D.tensor s w‖ ≤ D.first.size w
  /-- Scaling in dimension two. -/
  scaling : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w, ‖D.dilate d w‖ ≤ ‖w‖
  /-- The gradient mass norm is invariant under a two-dimensional dilation. -/
  high : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w ∈ D.first.space,
    D.dilate d w ∈ D.first.space ∧ D.first.size (D.dilate d w) ≤ D.first.size w
  /-- Density on the whole plane, expressed by convergence in mass and of norms. -/
  density : ∀ w ∈ D.first.space, ∃ u : ℕ → R,
    (∀ n, u n ∈ D.smooth ∧ u n ∈ D.first.space) ∧ Tendsto u atTop (𝓝 w) ∧
    Tendsto (fun n => D.first.size (u n)) atTop (𝓝 (D.first.size w))

variable (a : Dilations D B) (hd : d ∈ Ioo (0:ℝ) (1/2))
include a hd

/-- Displacement estimate for a smooth field on the expanded argument.
The ratio along the affine segment is uniformly bounded away from zero. -/
theorem Dilations.smooth_bound {w : R} (hs : w ∈ D.smooth) (hw : w ∈ D.first.space) :
    ‖D.cut w-D.cut (D.dilate d w)‖ ≤ 2*B.b*d*D.first.size w := by
  let f := fun t => D.pull (segmentRatio d t) w
  let g := fun t => (d/(1-d)) • D.radial (D.tensor (segmentRatio d t) w)
  have hp : 0 < 1-d := by linarith [hd.2]
  have ht := hd.1
  have hpos (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : 0 < segmentRatio d t := by
    unfold segmentRatio
    have h₁ : t ≤ t/(1-d) := (le_div_iff₀ hp).mpr (by linarith [mul_nonneg h.1 ht.le])
    linarith
  have hder (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f (g t) (Icc (0:ℝ) 1) t := by
    have h₁ : HasDerivAt (segmentRatio d) (d/(1-d)) t := by
      convert ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).add
        ((hasDerivAt_id' t).div_const (1-d)) using 1
      field_simp
      ring
    exact ((a.derivative _ hs _ (hpos t h)).scomp t h₁).hasDerivWithinAt
  have hb (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) : ‖g t‖ ≤ 2*B.b*d*D.first.size w := by
    have h₁ := (a.radius _).trans (mul_le_mul_of_nonneg_left
      (a.change _ hw _ (hpos t h) (segment_bounds hd h).1) B.outer.le)
    have h₂ : d/(1-d) ≤ 2*d := (div_le_iff₀ hp).mpr
      (by linarith only [mul_le_mul_of_nonneg_left hd.2.le ht.le])
    unfold g
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ d/(1-d))]
    exact (mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have e := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  unfold f at e
  simp only [segmentRatio,sub_self,zero_add,one_div,sub_zero,add_zero,zero_div,a.start,
    a.finish _ hd,norm_one,mul_one] at e
  rwa [norm_sub_rev]

/-- Pass from the smooth displacement estimate to an arbitrary H¹
summand in a whole-plane interpolation decomposition. -/
theorem Dilations.bound {w : R} (hw : w ∈ D.first.space) :
    ‖D.cut w-D.cut (D.dilate d w)‖ ≤ 2*B.b*d*D.first.size w := by
  obtain ⟨u,hu,hv,hb⟩ := a.density _ hw
  have h₁ := D.cut.continuous.continuousAt.tendsto.comp hv
  have h₂ := D.cut.continuous.continuousAt.tendsto.comp
    ((D.dilate d).continuous.continuousAt.tendsto.comp hv)
  exact le_of_tendsto_of_tendsto' (h₁.sub h₂).norm (tendsto_const_nhds.mul hb)
    (fun n => a.smooth_bound hd (hu n).1 (hu n).2)

end CNSAV.FEM
