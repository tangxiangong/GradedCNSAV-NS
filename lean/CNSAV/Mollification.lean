import CNSAV.Dilation

/-! The approximation used for both solenoidal density and the
fractional projection. Its ingredients are dilation, supported
mollification, zero extension and restriction. -/

namespace CNSAV.FEM
open Set Filter Scale Spatial
open scoped Topology

variable {R W M : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Ω : Polygon} {B : Radii Ω} {d A r : ℝ} {X : Fields W} {P : W →L[ℝ] W}
variable {D : PlaneMaps R W M} {Z : Submodule ℝ W}

/-- Elementary support, trace and divergence identities on a polygon.
Z denotes smooth compactly supported fields in the physical domain. -/
structure SupportRules (D : PlaneMaps R W M) (B : Radii Ω)
    (P : W →L[ℝ] W) (Z : Submodule ℝ W) : Prop where
  /-- Zero extension has support in the closed polygon. -/
  zero : ∀ x, D.supp (D.zero x) ⊆ closure Ω.region
  /-- Zero normal trace gives distributionally divergence-free extension. -/
  extend : ∀ x, P x=x → D.zero x ∈ D.free
  /-- Dilation preserves the divergence condition. -/
  scale : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w ∈ D.free, D.dilate d w ∈ D.free
  /-- Support of the rescaled function. -/
  scaled : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w,
    D.supp (D.dilate d w) ⊆ B.shrink d '' D.supp w
  /-- Differentiation commutes with convolution. -/
  commute : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w ∈ D.free, D.moll d w ∈ D.free
  /-- Support sum for convolution by a kernel supported in the ad-ball. -/
  sum : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w, ∀ z ∈ D.supp (D.moll d w),
    ∃ y ∈ D.supp w, ∃ b, ‖b‖ ≤ B.a*d ∧ y+b=z
  /-- Smoothing followed by restriction of a field supported in the domain. -/
  smooth : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w, D.supp (D.moll d w) ⊆ Ω.region →
    D.cut (D.moll d w) ∈ Z
  /-- Zero normal trace of a field supported inside the domain. -/
  cut : ∀ w ∈ D.free, D.supp w ⊆ Ω.region → P (D.cut w)=D.cut w

/-- Whole-plane convolution facts. The two endpoint estimates for
the combined approximation operator are derived below. -/
structure Convolution (D : PlaneMaps R W M) (X : Fields W) (A : ℝ) : Prop where
  /-- Young's inequality with a nonnegative unit-mass kernel. -/
  mass : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w, ‖D.moll d w‖ ≤ ‖w‖
  /-- Derivative on the scaled kernel. -/
  derivative : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w, D.moll d w ∈ D.first.space ∧
    d*D.first.size (D.moll d w) ≤ A*‖w‖
  /-- Derivative on the input. -/
  smooth : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w ∈ D.first.space,
    D.first.size (D.moll d w) ≤ D.first.size w
  /-- Usual first-order mollifier error by the translation estimate. -/
  difference : ∀ d ∈ Ioo (0:ℝ) (1/2), ∀ w ∈ D.first.space,
    ‖w-D.moll d w‖ ≤ A*d*D.first.size w
  /-- Restriction decreases the gradient norm. -/
  grad : ∀ w ∈ D.first.space, D.cut w ∈ X.dir → X.grad (D.cut w) ≤ D.first.size w
  /-- Density of H¹ fields in mass on the plane. -/
  dense : ∀ u : R, ∀ ρ : ℝ, 0 < ρ → ∃ w ∈ D.first.space, ‖u-w‖ ≤ ρ

/-- Linear approximation by inward dilation and mollification. -/
noncomputable def smoothAt (D : PlaneMaps R W M) (d : ℝ) :=
  D.cut.comp ((D.moll d).comp (D.dilate d))

/-- Coefficient simultaneously controlling the two endpoint estimates. -/
noncomputable def mollCost (b A : ℝ) := 2+2*b+A

/-- The approximation of a solenoidal datum is a smooth solenoidal
test of compact support in the original polygon. -/
theorem SupportRules.test (p : SupportRules D B P Z) (hd : d ∈ Ioo (0:ℝ) (1/2))
    {x : W} (hx : P x=x) :
    smoothAt D d (D.zero x) ∈ Z ∧ P (smoothAt D d (D.zero x))=smoothAt D d (D.zero x) := by
  have hs : D.supp (D.moll d (D.dilate d (D.zero x))) ⊆ Ω.region := by
    intro z hz
    obtain ⟨y,hy,b,hb,rfl⟩ := p.sum d hd _ z hz
    obtain ⟨t,ht,rfl⟩ := p.scaled d hd _ hy
    exact B.support hd (p.zero _ ht) hb
  exact ⟨p.smooth _ hd _ hs,p.cut _ (p.commute _ hd _ (p.scale _ hd _ (p.extend _ hx))) hs⟩

variable (a : Dilations D B) (c : Convolution D X A) (hA : 1 ≤ A)
    (hd : d ∈ Ioo (0:ℝ) (1/2))
include a c hd

/-- Dissipation-free endpoint bound for the approximation operator. -/
theorem moll_mass (w : R) : ‖smoothAt D d w‖ ≤ ‖w‖ :=
  (a.mass _).trans ((c.mass d hd _).trans (a.scaling d hd w))

include hA

/-- The endpoint estimates for the two pieces of any decomposition.
The H¹ quantity on the left is measured on the plane, before restriction. -/
theorem moll_endpoints (w : R) :
    let M := mollCost B.b A
    let z := D.moll d (D.dilate d w)
    ‖D.cut w-smoothAt D d w‖+d*D.first.size z ≤ M*‖w‖ ∧
    (w ∈ D.first.space → ‖D.cut w-smoothAt D d w‖+d*D.first.size z ≤ M*d*D.first.size w) := by
  intro M z
  have hp := B.outer
  have ht := hd.1
  have ha := zero_le_one.trans hA
  unfold M mollCost z
  constructor
  · have h₁ := (c.derivative d hd (D.dilate d w)).2.trans
      (mul_le_mul_of_nonneg_left (a.scaling d hd w) ha)
    linarith only [h₁,a.mass w,moll_mass a c hd w,norm_sub_le (D.cut w) (smoothAt D d w),
      mul_nonneg hp.le (norm_nonneg w)]
  intro hw
  obtain ⟨hy,hy'⟩ := a.high d hd w hw
  have h₁ := (c.difference d hd _ hy).trans (mul_le_mul_of_nonneg_left hy' (by positivity))
  have h₂ := (a.mass _).trans h₁
  rw [map_sub] at h₂
  have h₃ := (c.smooth d hd _ hy).trans hy'
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (D.cut w) (D.cut (D.dilate d w)) (smoothAt D d w)
  change ‖D.cut (D.dilate d w)-smoothAt D d w‖ ≤ _ at h₂
  linarith only [h₂,h₄,a.bound hd hw,mul_le_mul_of_nonneg_left h₃ ht.le,
    mul_nonneg ht.le (D.first.nonneg w)]

/-- Bound the trial cost by any whole-plane decomposition. No separate
boundary condition is needed on either of its two summands. -/
theorem moll_decomposition {x : W} (hx : smoothAt D d (D.zero x) ∈ X.dir)
    {z : R} (hz : z ∈ D.first.space) :
    ‖x-smoothAt D d (D.zero x)‖+d*X.grad (smoothAt D d (D.zero x)) ≤
      mollCost B.b A*(‖D.zero x-z‖+d*D.first.size z) := by
  let U := D.zero x-z
  let F := (D.moll d).comp (D.dilate d)
  have hs : F (D.zero x)=F U+F z := by rw [← map_add]; simp [U]
  have h₁ : X.grad (smoothAt D d (D.zero x)) ≤ D.first.size (F U)+D.first.size (F z) := by
    have hf (v) : F v ∈ D.first.space := (c.derivative d hd _).1
    apply (c.grad _ (hf (D.zero x)) hx).trans
    rw [hs]
    exact D.first.add _ (hf _) _ (hf _)
  have he : x-smoothAt D d (D.zero x)=(D.cut U-smoothAt D d U)+(D.cut z-smoothAt D d z) := by
    unfold U
    rw [map_sub,map_sub,a.left]
    abel
  rw [he]
  have h₂ := norm_add_le (D.cut U-smoothAt D d U) (D.cut z-smoothAt D d z)
  have h₃ := (moll_endpoints a c hA hd U).1
  have h₄ := (moll_endpoints a c hA hd z).2 hz
  unfold F at h₁
  simp only [ContinuousLinearMap.comp_apply] at h₁
  change _ ≤ mollCost B.b A*(‖U‖+_)
  linarith only [h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₁ hd.1.le]

end CNSAV.FEM
