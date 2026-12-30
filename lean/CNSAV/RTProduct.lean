import CNSAV.ShiftedLoad
import CNSAV.FractionalProjection

/-! The fractional RT correction and domain estimate before mass
projection. The negative and positive powers of the same mesh
length cancel exactly. -/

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
variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]

variable (m : MeshAnalysis E Y O K D L mesh e S B r)
    (g : Galerkin X P D ι J G Z) (d : DomainBounds X S r A)

/-- Coefficient of the discontinuous correction after cancellation. -/
noncomputable def correctionCost (r A : ℝ) := polyCost r A*rtUniform A*(2*A^2)

/-- Nonnegativity of the correction coefficient. -/
theorem correctionCost_nonneg (ha : 0 < A) (r : ℝ) : 0 ≤ correctionCost r A := by
  have hh : 0 ≤ brokenCost r A := Real.sqrt_nonneg _
  have hu := rtUniform_nonneg ha
  unfold correctionCost polyCost
  positivity

/-- Uniform coefficient for the full projected load. -/
noncomputable def productCost (r A b : ℝ) :=
  fractionalCost A b*(domainCost A+correctionCost r A)*embeddingCost r A

/-- All coefficients in the mass projection estimate are nonnegative. -/
theorem fractionalCost_nonneg (rad : Radii Ω) (ha : 1 ≤ A) : 0 ≤ fractionalCost A rad.b := by
  have := solenoidalCost_pos rad ha
  unfold fractionalCost pressureCost potentialCost
  positivity

include m g d

/-- The RT difference gains h^r in L^(2/r). Since both factors
are polynomials on each cell, the broken estimate costs exactly h⁻ʳ. -/
theorem MeshAnalysis.correction (v w : V) :
    let z := X.adv (D (ι v)-ι v) (ι w)
    z ∈ S.low.space ∧ S.low.size z ≤ correctionCost r A*‖J.symm v‖*S.high.size (ι w) := by
  intro z
  have ha := zero_lt_one.trans_le m.elliptic.one
  have ht := m.mixed.pos
  have hr := m.normsOnDomain.exponent
  have hs : 1-r ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩
  have hb := X.bounded.sub_mem (g.flux.bounded (ι v)) (g.bounded v)
  have hp := m.spaces.product m.coordinates m.projection (E.member v) (E.member w) hb
  obtain ⟨hm,he⟩ := polynomial_inverse m.broken m.differenceSpaces m.exponent ht hp
  have h₁ := m.adv.finite _ hr _ hb _ (g.dir w) (m.finiteGradient w hs)
  have h₂ := m.toRTData.difference ⟨hr.1.le,hr.2.le⟩ v
  have h₃ := d.gradient _ (g.dir w) (m.high w).1
  have hc := h₁.trans (mul_le_mul h₂ h₃ (X.gp_nonneg _ _) ((X.lp_nonneg _ _).trans h₂))
  have hf : 0 ≤ polyCost r A := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  refine ⟨hm,(he.trans (mul_le_mul_of_nonneg_left hc (by positivity))).trans_eq ?_⟩
  rw [Real.rpow_neg ht.le]
  unfold correctionCost
  have hh := Real.rpow_pos_of_pos ht r
  field_simp

/-- The unprojected product really belongs to H^r. Its two
pieces are estimated separately. Only the conforming supremum and
the gradient of the advector occur in this bound. -/
theorem MeshAnalysis.raw (prod : DomainProduct X S A) (v w : V) :
    let z := X.adv (D (ι v)) (ι w)
    z ∈ S.low.space ∧ S.low.size z ≤
      (domainCost A+correctionCost r A)*embeddingCost r A*(X.lp 0 (ι v)+‖J.symm v‖)*‖fractional J 1 r w‖ := by
  intro z
  have ha := zero_lt_one.trans_le m.elliptic.one
  have hd : 0 ≤ domainCost A := by unfold domainCost columnCost; positivity
  have hc := correctionCost_nonneg ha r
  obtain ⟨hv,he⟩ := prod _ (g.dir v) (g.bounded v) (m.high v).1 _ (g.dir w) (m.high w).1
  obtain ⟨hm,hh⟩ := m.correction g d v w
  have h₁ := S.low.space.add_mem hm hv
  have h₂ := S.low.add _ hm _ hv
  rw [X.adv_sub _ (g.flux.bounded _) _ (g.bounded v) _ (g.dir w),sub_add_cancel] at h₁ h₂
  rw [X.adv_sub _ (g.flux.bounded _) _ (g.bounded v) _ (g.dir w)] at hh
  rw [g.grad] at he
  have h₃ := X.lp_nonneg 0 (ι v)
  have h₄ := mul_le_mul_of_nonneg_left (m.high w).2
    (mul_nonneg hd (add_nonneg h₃ (norm_nonneg (J.symm v))))
  have h₅ := mul_le_mul (mul_le_mul_of_nonneg_left
    (show ‖J.symm v‖ ≤ X.lp 0 (ι v)+‖J.symm v‖ from le_add_of_nonneg_left h₃) hc) (m.high w).2
    (S.high.nonneg _) (mul_nonneg hc (add_nonneg h₃ (norm_nonneg _)))
  exact ⟨h₁,(h₂.trans (add_le_add (hh.trans h₅) (he.trans h₄))).trans_eq (by ring)⟩

end CNSAV.FEM
