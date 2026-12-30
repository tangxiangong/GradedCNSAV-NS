import CNSAV.BrokenFields

/-! Embedding of the discrete order 1+r space in the ordinary Sobolev
space of the same order, including the jumps of the element gradients. -/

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
open Set MeasureTheory Filter Scale
variable {Ω : Polygon} {n k : ℕ} {mesh : Triangulation Ω n h A}
    {F : Forms X P M Q} {E : Pair F J ι} {Y : Pressures Q} {D : W →L[ℝ] W}
variable {e : Element} {L : Coordinates W Q} {u v w : W}
variable {S : Sobolev W} {r : ℝ} {B : W → ℝ}
variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]
variable (a : Elliptic F Y K A) (m : MeshEstimates E Y h A)
    (i : Interpolation X S r A) (b : BrokenFields mesh E L B)
    (d : DifferenceSpaces X L S r A) (hr : r ∈ Ioo (0:ℝ) (1/2))

/-- Cost of a gradient and a mesh-weighted broken Hessian error. -/
noncomputable def derivativeCost (A : ℝ) := (1+A)*gapCost A+A+A^3

/-- Cost of the discrete-to-continuous high-order embedding. -/
noncomputable def embeddingCost (r A : ℝ) :=
  liftHighCost A+brokenCost r A*derivativeCost A*(A+1)*(Real.sqrt (normal r))⁻¹

include a m b

/-- The gradient and scaled Hessian of the lift error are both first
order in h, measured against the discrete Stokes image. -/
theorem lift_hessian (v : V) :
    let z := lifting K J ι v
    X.grad (z-ι v)+h*B (z-ι v) ≤ derivativeCost A*h*‖stokesOperator J v‖ := by
  intro z
  have ha := zero_le_one.trans a.one
  have ht := m.pos
  obtain ⟨hz,_,hs⟩ := lift_strong (J := J) (ι := ι) a v
  have h₁ := hessian_control b ht hz (E.member v)
  have h₂ := lift_gradient a m v
  unfold derivativeCost z
  linarith only [h₁,mul_le_mul_of_nonneg_left hs (show 0 ≤ h+A^2*h by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+A by positivity)]

include d hr

/-- The first bound for the gap before interpolation, with the
original power of the diameter and the true discrete Stokes image. -/
theorem lift_gap_stiff (v : V) :
    let x := lifting K J ι v-ι v
    x ∈ S.high.space ∧ S.high.size x ≤
      brokenCost r A*derivativeCost A*h^(1-r)*‖stokesOperator J v‖ := by
  have ht := m.pos
  have hc : 0 ≤ brokenCost r A := Real.sqrt_nonneg _
  obtain ⟨hm,hf⟩ := gradient_fractional b d hr ht (lift_strong (J := J) (ι := ι) a v).1 (E.member v)
  refine ⟨hm,(hf.trans (mul_le_mul_of_nonneg_left (lift_hessian a m b v)
    (by positivity))).trans_eq ?_⟩
  rw [sub_eq_add_neg,Real.rpow_add ht,Real.rpow_one]
  ring

/-- Fractional estimate for the gap between the lift and the discrete
velocity. The inverse factor h⁻ʳ is canceled by the estimate at the
actual length h in the K functional. -/
theorem lift_gap (v : V) :
    let x := lifting K J ι v-ι v
    x ∈ S.high.space ∧ S.high.size x ≤
      brokenCost r A*derivativeCost A*(A+1)*(Real.sqrt (normal r))⁻¹*
        ‖fractional J 1 r v‖ := by
  have ha := zero_lt_one.trans_le a.one
  have hc : 0 ≤ brokenCost r A := Real.sqrt_nonneg _
  have hu := gapCost_pos ha
  have h' : 0 ≤ derivativeCost A := by unfold derivativeCost; positivity
  have hs : r ∈ Ioo (0:ℝ) 1 := ⟨hr.1,by linarith [hr.2]⟩
  obtain ⟨hm,hg⟩ := lift_gap_stiff a m b d hr v
  have hi := fractional_inverse a m hs v
  rw [norm_power J 1 hs v] at hi
  exact ⟨hm,by linarith only [hg,mul_le_mul_of_nonneg_left hi (mul_nonneg hc h')]⟩

include i

/-- The discrete interpolation norm controls the actual H^(1+r)
norm of the conforming velocity. -/
theorem high_embedding (v : V) :
    ι v ∈ S.high.space ∧ S.high.size (ι v) ≤ embeddingCost r A*‖fractional J 1 r v‖ := by
  obtain ⟨hz,hl⟩ := lift_fractional i a m v
  obtain ⟨hx,hg⟩ := lift_gap a m b d hr v
  have h₁ := S.high.space.sub_mem hz hx
  have h₂ := S.high.sub hz hx
  rw [sub_sub_cancel] at h₁ h₂
  exact ⟨h₁,(h₂.trans (add_le_add hl hg)).trans_eq (by unfold embeddingCost; ring)⟩

end CNSAV.FEM
