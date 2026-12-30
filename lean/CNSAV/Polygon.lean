import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Module

/-! Geometry of the actual two-dimensional polygon. Dilation is
centered at an arbitrary interior point, so the coordinates do not
require any symmetry or special position of the domain. -/

namespace CNSAV.FEM
open Set Metric
open scoped RealInnerProductSpace

/-- The real Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- An open, bounded, nonempty convex polygon in the plane. -/
structure Polygon where
  /-- Domain of the boundary value problem. -/
  region : Set Plane
  /-- The PDE is posed on the open interior. -/
  isOpen : IsOpen region
  /-- Nonempty interior. -/
  nonempty : region.Nonempty
  /-- Bounded physical domain. -/
  bounded : Bornology.IsBounded region
  /-- Convexity of the domain. -/
  convex : Convex ℝ region
  /-- Polygonal boundary described by a finite convex hull. -/
  polygonal : ∃ vertices : Finset Plane, closure region=convexHull ℝ (vertices : Set Plane)

/-- Concentric inner and outer balls for the dilation estimates. -/
structure Radii (Ω : Polygon) where
  /-- Center of both balls. -/
  center : Plane
  /-- Half the radius of the inner ball. -/
  a : ℝ
  /-- Outer radius. -/
  b : ℝ
  /-- A genuine ball is available. -/
  pos : 0 < a
  /-- Outer radius is positive. -/
  outer : 0 < b
  /-- Inner inclusion used for convolution support. -/
  inside : ball center (2*a) ⊆ Ω.region
  /-- Outer inclusion used for the speed bound. -/
  outside : Ω.region ⊆ ball center b

/-- Every admissible polygon admits the two radii. -/
theorem Polygon.radii (Ω : Polygon) : Nonempty (Radii Ω) := by
  obtain ⟨x,hx⟩ := Ω.nonempty
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
  obtain ⟨b,hb,ho⟩ := Ω.bounded.subset_ball_lt 0 x
  exact ⟨x,r/2,b,half_pos hr,hb,by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)],ho⟩

variable {Ω : Polygon} (B : Radii Ω) {d : ℝ}

/-- Image of a support point under the inward dilation. -/
noncomputable def Radii.shrink (d : ℝ) (x : Plane) := (1-d) • x+d • B.center

/-- A whole closed mollifier ball around every dilated boundary
point lies in the open domain. -/
theorem Radii.support (hd : d ∈ Ioo (0:ℝ) (1/2)) {x y : Plane}
    (hx : x ∈ closure Ω.region) (hy : ‖y‖ ≤ B.a*d) :
    B.shrink d x+y ∈ Ω.region := by
  have hp := hd.1
  have hi : B.center+d⁻¹ • y ∈ interior Ω.region := by
    rw [Ω.isOpen.interior_eq]
    apply B.inside
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
      (by positivity : 0 ≤ d⁻¹)]
    apply (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hp.le)).trans_lt
    rw [← mul_assoc,mul_comm _ B.a,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
    linarith [B.pos]
  have h := Ω.convex.combo_closure_interior_mem_interior hx hi
    (by linarith [hd.2] : 0 ≤ 1-d) hp (sub_add_cancel _ _)
  rw [Ω.isOpen.interior_eq,smul_add,smul_inv_smul₀ hp.ne',← add_assoc] at h
  exact h

/-- The inverse dilation about the chosen center. -/
noncomputable def Radii.expand (d : ℝ) (x : Plane) :=
  B.center+(1-d)⁻¹ • (x-B.center)

/-- On the physical domain the segment to the dilated argument has
uniform speed at most 2bd. -/
theorem Radii.speed (hd : d ∈ Ioo (0:ℝ) (1/2)) {x : Plane} (hx : x ∈ Ω.region) :
    ‖B.expand d x-x‖ ≤ 2*B.b*d := by
  have hp : 0 < 1-d := by linarith [hd.2]
  have he : B.expand d x-x=(d/(1-d)) • (x-B.center) := by
    rw [expand,show d/(1-d)=(1-d)⁻¹-1 by field_simp; ring]
    module
  have hb := B.outside hx
  rw [Metric.mem_ball,dist_eq_norm] at hb
  have ht := hd.1
  rw [he,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hb.le (by positivity : 0 ≤ d/(1-d))).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hd.2.le (mul_nonneg ht.le B.outer.le)]

/-- Scale of the affine map on the interpolation segment. -/
noncomputable def segmentRatio (d t : ℝ) := 1-t+t/(1-d)

/-- The spatial Jacobian on the segment lies between one and four. -/
theorem segment_bounds (hd : d ∈ Ioo (0:ℝ) (1/2)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    1 ≤ (segmentRatio d t)^2 ∧ (segmentRatio d t)^2 ≤ 4 := by
  have hp : 0 < 1-d := by linarith [hd.2]
  have h₁ : t ≤ t/(1-d) := (le_div_iff₀ hp).mpr
    (by linarith only [mul_nonneg ht.1 hd.1.le])
  have h₂ : t/(1-d) ≤ 2*t := (div_le_iff₀ hp).mpr
    (by linarith only [mul_le_mul_of_nonneg_left hd.2.le ht.1])
  unfold segmentRatio
  constructor
  · exact one_le_pow₀ (by linarith)
  · exact (pow_le_pow_left₀ (by linarith) (by linarith [ht.2] : 1-t+t/(1-d) ≤ 2) 2).trans
      (by norm_num)

end CNSAV.FEM
