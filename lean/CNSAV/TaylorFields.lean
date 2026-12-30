import CNSAV.TaylorWeak
import CNSAV.TriangleDomain

/-! Apply the weak estimate using a physical gradient stored as vector or tensor components. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Whole E} {G : Whole (Plane →L[ℝ] E)}
    {f : Plane → E} {g : Plane → Plane →L[ℝ] E}
    {B : Radii Ω} {x y z : Plane} {r s R M : ℝ}
variable {H : Whole (Plane →L[ℝ] Plane →L[ℝ] E)} {h : ℝ} {T : Triangle}
namespace Taylor
variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
    {q : Plane → J} {P : Plane → Plane →L[ℝ] J}
    {L : J →L[ℝ] Plane →L[ℝ] E}

private theorem lift_field (hm : MemLp f 2 (area Ω)) :
    ∃ F : Whole E, F =ᵐ[area Ω] f ∧ ‖F‖^2=∫ x, ‖f x‖^2 ∂area Ω := by
  let u := hm.toLp f
  refine ⟨spread Ω E u,EventuallyEq.trans (ae_restrict_of_ae (spread_ae _))
    ((rep_ae u).trans hm.coeFn_toLp),?_⟩
  rw [LinearIsometry.norm_map,l2_square hm]

variable [CompleteSpace E] [CompleteSpace J]

/-- Apply the fixed linear representation of the gradient to its
weak derivative by commuting a bounded linear map with the integral. -/
theorem postcompose (hh : WeakDerivative Ω.region q P)
    (hq : Integrable q) (hp : Integrable P) (L : J →L[ℝ] Plane →L[ℝ] E) :
    WeakDerivative Ω.region (fun x => L (q x)) (fun x => L.comp (P x)) := by
  apply weak_iff.mpr
  intro φ ht v
  have hi : Integrable (fun x => P x v) := (ContinuousLinearMap.apply ℝ J v).integrable_comp hp
  have h₁ := hi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    ht.1.continuous ht.2.1
  have h₂ := hq.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    ((ht.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v)))
    (ht.2.1.fderiv_apply ℝ v)
  have he := congrArg L (weak_iff.mp hh _ ht v)
  rw [map_neg,← L.integral_comp_comm h₁,← L.integral_comp_comm h₂] at he
  simp only [map_smul] at he
  exact he

omit [CompleteSpace J] in
/-- An L² field can be mapped through a contraction and represented
on the whole plane with mass bounded by the original polygon integral. -/
theorem lifted_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hm : MemLp q 2 (area Ω)) (A : J →L[ℝ] F) (ha : ∀ z, ‖A z‖ ≤ ‖z‖) :
    ∃ W : Whole F, W =ᵐ[area Ω] (fun x => A (q x)) ∧
    ‖W‖^2 ≤ ∫ x, ‖q x‖^2 ∂area Ω := by
  obtain ⟨Q,hQ,hu⟩ := lift_field hm
  refine ⟨A.compLp Q,EventuallyEq.trans (ae_restrict_of_ae (A.coeFn_compLp Q))
    (hQ.mono fun _ h => congrArg A h),?_⟩
  have h : ‖A.compLp Q‖ ≤ ‖Q‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [A.coeFn_compLp Q] with x hx
    rw [hx]
    exact ha _
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq hu

/-- A norm-contracting representation of the first derivative by
components preserves the local Hessian bound, with the original cell measure. -/
theorem physical (hc : ContinuousOn f (closure Ω.region)) (hm : MemLp f 2 (area Ω))
    (hl : ‖L‖ ≤ 1) (hq : Integrable q) (hp : Integrable P)
    (mq : MemLp q 2 (area Ω)) (mp : MemLp P 2 (area Ω))
    (hd : WeakDerivative Ω.region f (fun x => L (q x))) (hh : WeakDerivative Ω.region q P)
    (hy : y ∈ closure Ω.region) :
    Integrable (fun x => ‖remainder f (fun z => L (q z)) y x‖^2) (area Ω) ∧
    (∫ x, ‖remainder f (fun z => L (q z)) y x‖^2 ∂area Ω) ≤
      (diam Ω.region)^4*∫ x, ‖P x‖^2 ∂area Ω := by
  obtain ⟨X,hx,_⟩ := lift_field hm
  obtain ⟨G,hg,_⟩ := lifted_map mq L fun z =>
    (L.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hl)
  let D := ContinuousLinearMap.compL ℝ Plane J (Plane →L[ℝ] E) L
  obtain ⟨V,hb,hv⟩ := lifted_map (J := Plane →L[ℝ] J)
    (F := Plane →L[ℝ] Plane →L[ℝ] E) (q := P) mp D fun z =>
    (L.opNorm_comp_le z).trans (mul_le_of_le_one_left (norm_nonneg _) hl)
  have hd' : WeakDerivative Ω.region X G := hd.congr hx.symm hg.symm
  have hh' : WeakDerivative Ω.region G V := (postcompose hh hq hp L).congr hg.symm hb.symm
  have a := weak hc hx hg hd' hh' hy
  exact ⟨a.1,a.2.trans (mul_le_mul_of_nonneg_left hv (by positivity))⟩

end Taylor

end CNSAV.Domain
