import CNSAV.ContinuousFlux
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Testing a weak divergence with an affine multiple of a compact scalar test. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Whole E} {p : Plane → E} {s r : ℕ → ℝ} {c x : Plane}
variable {T : Triangle} {f : Plane → Plane} {δ k : Plane → ℝ}
    {K O : Set Plane} {R a b : ℝ} {u v z : Plane} {F : Whole Plane} {D : Whole ℝ}

/-- The Cartesian gradient of the test multiplied by the affine pressure. -/
theorem affine_gradient {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ) (u x : Plane) (a : ℝ) :
    nabla (fun y => φ y*(⟪u,y⟫+a)) x=
      φ x • u + (⟪u,x⟫+a) • nabla φ x := by
  have hc : ContDiff ℝ ∞ (fun y => ⟪u,y⟫+a) :=
    (contDiff_const.inner ℝ contDiff_id).add contDiff_const
  ext i
  rw [nabla_apply,fderiv_fun_mul (hφ.differentiable (by simp) x)
    (hc.differentiable (by simp) x),ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,fderiv_add_const]
  rw [fderiv_inner_apply ℝ (differentiableAt_const u) (differentiableAt_fun_id (𝕜 := ℝ))]
  simp [PiLp.inner_apply,axis]

/-- Product rule for affine scalars on a single open element.
Continuity is used only for integrability on the bounded triangle. -/
theorem DivIn.affine (h : DivIn (interior T.cell) f δ)
    (hf : ContinuousOn f T.cell) (hd : MemLp δ 2 (volume.restrict (interior T.cell)))
    (u : Plane) (a : ℝ) :
    DivIn (interior T.cell) (fun x => (⟪u,x⟫+a) • f x)
      (fun x => (⟪u,x⟫+a)*δ x+⟪f x,u⟫) := by
  let w := fun x => ⟪u,x⟫+a
  have hw : ContDiff ℝ ∞ w := (contDiff_const.inner ℝ contDiff_id).add contDiff_const
  apply divIn_iff_inside.mpr
  intro φ ht
  have hp : TestOn (interior T.cell) (fun x => φ x*w x) :=
    ⟨ht.1.mul hw,ht.2.1.mul_right,(tsupport_mul_subset_left (f := φ) (g := w)).trans ht.2.2⟩
  have hc : Continuous (nabla φ) :=
    (show ContDiff ℝ ∞ (nabla φ) from (contDiff_piLp _).mpr fun i =>
      (ht.1.fderiv_right (by simp)).clm_apply contDiff_const).continuous
  have h₁ : IntegrableOn (fun x => φ x*w x*δ x) (interior T.cell) volume :=
    (compact_mass T.compact (ht.1.continuous.mul hw.continuous)).integrable_mul hd
  have h₂ : IntegrableOn (fun x => φ x*⟪f x,u⟫) (interior T.cell) volume :=
    (ht.1.continuous.continuousOn.mul (hf.inner continuousOn_const)
      |>.integrableOn_compact T.compact).mono_set interior_subset
  have h₃ : IntegrableOn (fun x => ⟪nabla φ x,w x • f x⟫) (interior T.cell) volume :=
    (hc.continuousOn.inner (hw.continuous.continuousOn.smul hf)
      |>.integrableOn_compact T.compact).mono_set interior_subset
  have he (x) : ⟪nabla (fun y => φ y*w y) x,f x⟫=
      φ x*⟪f x,u⟫ + ⟪nabla φ x,w x • f x⟫ := by
    unfold w
    rw [affine_gradient ht.1,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm u]
  have hi := divIn_iff_inside.mp h _ hp
  simp_rw [he] at hi
  rw [integral_add h₂ h₃] at hi
  change (∫ x in interior T.cell, φ x*(w x*δ x+⟪f x,u⟫))=_
  simp_rw [mul_add,← mul_assoc]
  rw [integral_add h₁ h₂,hi,neg_add,add_right_comm,neg_add_cancel,zero_add]

end CNSAV.Domain
