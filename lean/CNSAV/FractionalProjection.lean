import CNSAV.PressureProjection
import CNSAV.SolenoidalApprox

/-! Fractional stability of the mass projection on arbitrary loads.
The solenoidal component is compared with an interior mollification
and the pressure component is estimated by discrete orthogonality. -/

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
variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]
open Scale Set
variable {S : Sobolev W} {r : ℝ} (i : Interpolation X S r A)
variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {Ω : Polygon} {B : Radii Ω} {D : PlaneMaps R W M} {Z : Submodule ℝ W} {T : ClassNorm R}
    {O : ScalarOps W Q} {f : W} (l : Dilations D B) (c : Convolution D X A)
    (p : SupportRules D B P Z) (reg : Z ≤ X.reg) (ext : Extension D S T r A)
    (hr : r ∈ Ioo (0:ℝ) (1/2))

private theorem squared_cost {x y u v d b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 < d) (h : x+d*y ≤ b*(u+d*v)) :
    x^2+d^2*y^2 ≤ (2*b)^2*(u^2+d^2*v^2) := by
  linarith only [pow_le_pow_left₀ (show 0 ≤ x+d*y by positivity) h 2,
    mul_nonneg (mul_nonneg hd.le hx) hy,sq_nonneg (b*(u-d*v)),
    sq_nonneg (b*u),sq_nonneg (b*d*v)]

/-- Coefficient comparing solenoidal discrete and whole-plane K
functionals. The second argument is the fixed outer radius. -/
noncomputable def solenoidalCost (A b : ℝ) := 2*((1+projectionCost A)*mollCost b A)

/-- Uniform coefficient of the fractional projection estimate. -/
noncomputable def fractionalCost (A b : ℝ) :=
  solenoidalCost A b*A^2*(4*A^3)+pressureCost A*A

/-- Nonnegativity of the H¹ projection coefficient. -/
theorem projectionCost_pos (ha : 0 < A) : 0 < projectionCost A :=
  mul_pos (by positivity) (ritzCost_pos ha)

/-- Positivity of the comparison coefficient. -/
theorem solenoidalCost_pos (B : Radii Ω) (ha : 1 ≤ A) : 0 < solenoidalCost A B.b := by
  have h₁ := projectionCost_pos (zero_lt_one.trans_le ha)
  have h₂ := mollCost_ge B ha
  unfold solenoidalCost
  positivity


omit [CompleteSpace W] [CompleteSpace Q] in
/-- Zero trial gradient in the ambient space, via the differential
operator on the Dirichlet subspace. -/
private theorem grad_zero (F : Forms X P M Q) : X.grad 0=0 := by
  rw [← F.norm _ X.dir.zero_mem,map_zero,norm_zero]

include a m l c p reg ext

/-- K comparison for a solenoidal field of possibly nonzero tangential
trace. The input is the actual zero extension on the plane. -/
theorem projection_trial (hf : P f=f) (d : ℝ) (hd : 0 < d)
    (w : R) (hw : w ∈ (planeCouple D).high) :
    ∃ z ∈ (orders J 0).high, (orders J 0).cost (project ι f) d z ≤
      (solenoidalCost A B.b)^2*(planeCouple D).cost (D.zero f) d w := by
  obtain ⟨y,hy,hp,hb⟩ := solenoidal_trial l c p reg a.one ext (grad_zero F) hf hd hw
  have h₁ := project_mass ι (f-y)
  rw [map_sub] at h₁
  have h₂ := projection_stable a m hy hp
  have ha := projectionCost_pos (zero_lt_one.trans_le a.one)
  refine ⟨project ι y,Submodule.mem_top,?_⟩
  rw [orders_zero,solenoidalCost]
  change _ ≤ _*(‖D.zero f-w‖^2+d^2*D.first.size w^2)
  apply squared_cost (norm_nonneg _) (norm_nonneg _) hd
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hd.le,
    mul_nonneg ha.le (norm_nonneg (f-y)),mul_le_mul_of_nonneg_left hb
      (show 0 ≤ 1+projectionCost A by positivity)]

include hr i

/-- Subcritical stability on continuously solenoidal loads. -/
theorem projection_solenoidal (hf : P f=f) (hreg : f ∈ S.low.space) :
    ‖fractional J 0 r (project ι f)‖ ≤ solenoidalCost A B.b*A^2*S.low.size f := by
  obtain ⟨hz,hn⟩ := ext.zero hr f hreg
  have ht := ext.budget i.exponent (D.zero f) hz
  have hC := solenoidalCost_pos B a.one
  have h := ht.transfer hC (projection_trial a m l c p reg ext hf)
  have ha := a.one
  have h₀ := T.nonneg (D.zero f)
  exact (from_budget J 0 i.exponent _ (by positivity) h).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (zero_le_one.trans ha)) hC.le).trans_eq
      (by ring))

/-- The mass projection maps H^r into the discrete interpolation space
with a bound independent of h, including for non-solenoidal input. -/
theorem fractional_projection (stream : Stream F S O A) (pa : PotentialApprox E O h A)
    (hf : f ∈ S.low.space) :
    ‖fractional J 0 r (project ι f)‖ ≤ fractionalCost A B.b*S.low.size f := by
  obtain ⟨hp,hg⟩ := helmholtz a i stream hf
  have ha := a.one
  have hs := solenoidalCost_pos B ha
  have h₁ := (projection_solenoidal a m i l c p reg ext hr (a.inverse.project f) hp).trans
    (mul_le_mul_of_nonneg_left hg (by positivity))
  have h₂ := pressure_fractional a m i stream pa hf
  have h := norm_add_le (fractional J 0 r (project ι (P f)))
    (fractional J 0 r (project ι (f-P f)))
  rw [← map_add,← map_add,add_sub_cancel] at h
  exact (h.trans (add_le_add h₁ h₂)).trans_eq (by unfold fractionalCost; ring)

end CNSAV.FEM
