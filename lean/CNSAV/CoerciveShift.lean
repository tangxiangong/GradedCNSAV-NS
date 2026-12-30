import CNSAV.HeatTransfer
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Coercive regularization of the inverse Stokes operator on a real mass space. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P G : W →L[ℝ] W} {a t s δ C h : ℝ} {m n j : ℕ}

/-- Add a positive multiple of the ambient identity, including
on the kernel. The limit will have projected initial data. -/
noncomputable def shifted (K : W →L[ℝ] W) (δ : ℝ) := K+δ • ContinuousLinearMap.id ℝ W

/-- Exact action of a shift on an ambient vector. -/
theorem shifted_apply (K : W →L[ℝ] W) (δ : ℝ) (x : W) :
    shifted K δ x=K x+δ • x := rfl

/-- Operator-norm control of the difference of two shifts, including
the case of a zero-dimensional ambient space. -/
theorem shifted_diff (K : W →L[ℝ] W) (s t : ℝ) :
    ‖shifted K s-shifted K t‖ ≤ |s-t| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro x
  rw [ContinuousLinearMap.sub_apply,shifted_apply,shifted_apply,add_sub_add_left_eq_sub,
    ← sub_smul,norm_smul,Real.norm_eq_abs]

variable (p : Inverse K P) (hd : 0 < δ)
include p

/-- The shifted quadratic form is coercive with constant δ. -/
theorem Inverse.coercive (v : W) : δ*‖v‖*‖v‖ ≤ ⟪shifted K δ v,v⟫ := by
  rw [shifted_apply,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,sq,mul_assoc]
  exact le_add_of_nonneg_left (p.positive v)

include hd

/-- The shifted inverse is positive, self-adjoint and has trivial
kernel. The corresponding initial projection is the identity. -/
theorem Inverse.shifted : Inverse (Spatial.shifted K δ) (ContinuousLinearMap.id ℝ W) := by
  refine ⟨fun _ _ => rfl,fun _ => rfl,?_,?_,fun _ => rfl,?_⟩
  · intro x y
    rw [shifted_apply,shifted_apply,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,p.symmetric]
  · intro x
    exact le_trans (by positivity) (p.coercive (δ := δ) x)
  · intro x hx
    have h := p.coercive (δ := δ) x
    rw [hx,inner_zero_left] at h
    change x=0
    by_contra hn
    exact (show 0 < δ*‖x‖*‖x‖ by positivity).not_ge h

/-- Lax–Milgram supplies a bounded negative generator of the
regularized equation, for every strictly positive shift. -/
theorem Inverse.generator [CompleteSpace W] :
    ∃ G : W →L[ℝ] W, ∀ x, Spatial.shifted K δ (G x)= -x := by
  let B : W →L[ℝ] W →L[ℝ] ℝ := (innerSL ℝ).comp (Spatial.shifted K δ)
  have h : IsCoercive B := ⟨δ,hd,p.coercive (δ := δ)⟩
  let J := h.continuousLinearEquivOfBilin
  refine ⟨-J.symm.toContinuousLinearMap,fun x => ?_⟩
  have he (y : W) : J y=Spatial.shifted K δ y :=
    ext_inner_right ℝ fun z => h.continuousLinearEquivOfBilin_apply y z
  change Spatial.shifted K δ (-(J.symm x))= -x
  rw [map_neg,← he,J.apply_symm_apply]

end CNSAV.Spatial
