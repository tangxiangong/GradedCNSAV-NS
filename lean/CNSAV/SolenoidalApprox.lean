import CNSAV.Mollification

/-! Solenoidal density and a comparison of K functionals for the
zero extension. These are different applications of the same
compactly supported test fields. -/

namespace CNSAV.FEM
open Set Filter Scale Spatial
open scoped Topology

variable {R W M : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Ω : Polygon} {B : Radii Ω} {d A r : ℝ} {X : Fields W} {P : W →L[ℝ] W}
variable {D : PlaneMaps R W M} {Z : Submodule ℝ W}
variable {S : Sobolev W} (a : Dilations D B) (c : Convolution D X A)
    (p : SupportRules D B P Z) (reg : Z ≤ X.reg) (hA : 1 ≤ A)

/-- Smooth solenoidal fields in Z are dense in the projected mass space. -/
def TestDense (P : W →L[ℝ] W) (Z : Submodule ℝ W) :=
  ∀ x, P x=x → ∀ ρ : ℝ, 0 < ρ → ∃ z ∈ Z, P z=z ∧ ‖x-z‖ ≤ ρ

/-- Whole-plane couple with no boundary conditions. -/
noncomputable def planeCouple (D : PlaneMaps R W M) : Couple R :=
  ⟨D.first.space,Norm.norm,D.first.size⟩

/-- Ordinary zero extension in fractional Sobolev space and real
interpolation on the whole plane. McLean (2000), Lemma 3.32 and
Theorem 3.33 give the subcritical extension estimate. -/
structure Extension (D : PlaneMaps R W M) (S : Sobolev W) (T : ClassNorm R) (r A : ℝ) : Prop where
  /-- Zero extension is bounded for 0 < r < 1/2. -/
  zero : r ∈ Ioo (0:ℝ) (1/2) → ∀ z ∈ S.low.space, D.zero z ∈ T.space ∧
    T.size (D.zero z) ≤ A*S.low.size z
  /-- The plane H¹ norm controls the L² norm. -/
  mass : ∀ z ∈ D.first.space, ‖z‖ ≤ D.first.size z
  /-- The H^r norm bounds the real interpolation integral. -/
  budget : r ∈ Ioo (0:ℝ) 1 → ∀ z ∈ T.space, (planeCouple D).Budget z r (A*T.size z)

/-- The common coefficient dominates both long-scale trial constants. -/
theorem mollCost_ge (B : Radii Ω) (ha : 1 ≤ A) : 2 ≤ mollCost B.b A := by
  unfold mollCost
  linarith [B.outer]

include a c p reg hA

/-- A smooth, compactly supported solenoidal test at any prescribed
mass tolerance, with no positive regularity of the target. -/
theorem test_density : TestDense P Z := by
  intro x hx ρ hρ
  let C := mollCost B.b A
  have hc : 0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (mollCost_ge B hA)
  let η := ρ/(2*C)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨w,hw,hh⟩ := c.dense (D.zero x) η he
  let d := min (1/4) (η/(1+D.first.size w))
  have hs := D.first.nonneg w
  have hd : d ∈ Ioo (0:ℝ) (1/2) :=
    ⟨lt_min (by norm_num) (by positivity),(min_le_left _ _).trans_lt (by norm_num)⟩
  have ht : d*D.first.size w ≤ η :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hd.1.le).trans
      ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))
  obtain ⟨hy,hp⟩ := p.test hd hx
  refine ⟨_,hy,hp,?_⟩
  have h := moll_decomposition a c hA hd (X.regular (reg hy)) hw
  apply ((le_add_of_nonneg_right (mul_nonneg hd.1.le (X.grad_nonneg _))).trans h).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add hh ht) hc.le).trans_eq
    (by unfold η; field_simp; ring)

/-- A solenoidal trial for each whole-plane decomposition and every
positive length, with a zero trial at lengths at least one half. -/
theorem solenoidal_trial {T : ClassNorm R} (ext : Extension D S T r A)
    (zero : X.grad 0=0)
    {x : W} (hx : P x=x) (hd : 0 < d) {z : R} (hz : z ∈ D.first.space) :
    ∃ y ∈ X.dir, P y=y ∧ ‖x-y‖+d*X.grad y ≤
      mollCost B.b A*(‖D.zero x-z‖+d*D.first.size z) := by
  rcases lt_or_ge d (1/2) with hs|hs
  · obtain ⟨hy,hp⟩ := p.test ⟨hd,hs⟩ hx
    exact ⟨_,X.regular (reg hy),hp,moll_decomposition a c hA ⟨hd,hs⟩ (X.regular (reg hy)) hz⟩
  have h := a.mass (D.zero x)
  rw [a.left] at h
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (D.zero x) z 0
  rw [sub_zero,sub_zero] at h₁
  have hp := D.first.nonneg z
  have hm := mul_le_mul_of_nonneg_right (mollCost_ge B hA)
    (show 0 ≤ ‖D.zero x-z‖+d*D.first.size z by positivity)
  refine ⟨0,X.dir.zero_mem,map_zero P,?_⟩
  rw [sub_zero,zero]
  linarith only [h,h₁,hm,ext.mass z hz,norm_nonneg (D.zero x-z),
    mul_le_mul_of_nonneg_right hs hp]

end CNSAV.FEM
