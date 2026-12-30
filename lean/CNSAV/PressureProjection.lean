import CNSAV.Helmholtz

/-! The pressure contribution to a fractional mass projection.
One pressure approximant and two applications of the inverse estimate
remove all negative powers of h before interpolation. -/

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
variable {F : Forms X P M Q} {E : Pair F J ι}
variable {z : W} {π q : Q} {w : V}
variable {Y : Pressures Q} (a : Elliptic F Y K A) (m : MeshEstimates E Y h A)
open Scale Set
variable {S : Sobolev W} {r : ℝ} {O : ScalarOps W Q} {f : W}
    (i : Interpolation X S r A) (stream : Stream F S O A)
    (pa : PotentialApprox E O h A)

include i a stream

/-- The lower fractional Helmholtz bound using the full H¹ endpoint. -/
theorem helmholtz (hf : f ∈ S.low.space) :
    P f ∈ S.low.space ∧ S.low.size (P f) ≤ 4*A^3*S.low.size f := by
  have ha := i.one
  have hA := zero_le_one.trans ha
  have tr : (lowCouple S).Budget (P f) r (4*A*(A*S.low.size f)) := by
    apply (i.upper _ hf).transfer (by positivity)
    intro d _ w hw
    obtain ⟨hg,hh,_⟩ := stream.split hA hw
    refine ⟨P w,hg,Couple.cost_le (norm_nonneg _) (S.first.nonneg _) ?_ hh⟩
    change ‖P f-P w‖ ≤ 4*A*‖f-w‖
    rw [← map_sub]
    exact (a.inverse.mass _).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  have hn := S.low.nonneg f
  obtain ⟨hg,hh⟩ := i.lower _ _ (by positivity) tr
  exact ⟨hg,hh.trans_eq (by ring)⟩

/-- Common constant for the H¹ estimate on the projected pressure load. -/
noncomputable def pressureCost (A : ℝ) := 1+2*A^3*potentialCost A

variable [CompleteSpace W] [CompleteSpace V]

include pa m
omit a i in
/-- Mass of a projected pressure gradient. This bound concerns the
actual weakly solenoidal kernel and does not set this mass to zero. -/
theorem pressure_mass (ha : 0 ≤ A) {φ : Q} (hφ : φ ∈ O.normalized) :
    ‖project ι (O.grad φ)‖ ≤ 2*A^2*h*O.second.size φ := by
  obtain ⟨q,hq,hb⟩ := pa φ hφ
  let v := project ι (O.grad φ)
  have ht := m.pos
  have hn := O.second.nonneg φ
  rcases (norm_nonneg v).eq_or_lt with hv|hv
  · change ‖v‖ ≤ _
    rw [← hv]; positivity
  have he : ‖v‖^2= -⟪φ-q,F.div (ι v)⟫ := by
    rw [inner_sub_left,E.constraint v hq,sub_zero,← stream.parts _ hφ _ (E.conforming v),
      ← project_test]
    exact (real_inner_self_eq_norm_sq v).symm
  have h₁ := (abs_real_inner_le_norm (φ-q) (F.div (ι v))).trans
    (mul_le_mul hb (F.trace _ (E.conforming v)) (norm_nonneg _)
      ((norm_nonneg _).trans hb))
  rw [E.gradient] at h₁
  change ‖v‖ ≤ _
  apply le_of_mul_le_mul_right _ hv
  linarith only [he,(abs_le.mp h₁).1,
    mul_le_mul_of_nonneg_left (m.inverse v) (by positivity : 0 ≤ A*h*O.second.size φ)]

omit a i in
/-- Uniform H¹ stability for the pressure part after the mass
projection, from the preceding h gain. -/
theorem pressure_gradient (ha : 0 ≤ A) (hf : f ∈ S.first.space) :
    ‖J.symm (project ι (f-P f))‖ ≤ pressureCost A*S.first.size f := by
  obtain ⟨_,_,φ,hφ,hg,hb⟩ := stream.split ha hf
  have ht := m.pos
  rw [hg]
  have hm := (pressure_mass m stream pa ha hφ).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  apply le_of_mul_le_mul_left _ ht
  unfold pressureCost
  linarith only [m.inverse (project ι (O.grad φ)),mul_le_mul_of_nonneg_left hm ha,
    mul_nonneg ht.le (S.first.nonneg f)]

variable [CompleteSpace H] [FiniteDimensional ℝ V]

/-- The non-solenoidal component of an arbitrary fractional load
satisfies the required bound after discrete mass projection. -/
theorem pressure_fractional (hf : f ∈ S.low.space) :
    ‖fractional J 0 r (project ι (f-P f))‖ ≤ pressureCost A*A*S.low.size f := by
  have ha := zero_le_one.trans i.one
  have hd : 1 ≤ pressureCost A := by
    unfold pressureCost potentialCost
    exact le_add_of_nonneg_right (by positivity)
  have hn := S.low.nonneg f
  rw [mul_assoc]
  apply from_budget J 0 i.exponent _ (by positivity)
  apply (i.upper _ hf).transfer (zero_lt_one.trans_le hd)
  intro d _ w hw
  let z := project ι (w-P w)
  refine ⟨z,Submodule.mem_top,?_⟩
  rw [orders_zero,Couple.cost]
  have h₁ : ‖project ι (f-P f)-z‖ ≤ pressureCost A*‖f-w‖ := by
    unfold z
    rw [← map_sub,show f-P f-(w-P w)=f-w-P (f-w) by rw [map_sub];abel]
    exact ((project_mass ι _).trans (complement a.inverse _)).trans
      (le_mul_of_one_le_left (norm_nonneg _) hd)
  have h₂ : ‖J.symm z‖ ≤ pressureCost A*S.first.size w :=
    pressure_gradient m stream pa ha hw
  change _ ≤ _*(‖f-w‖^2+d^2*S.first.size w^2)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (sq_nonneg d)]

end CNSAV.FEM
