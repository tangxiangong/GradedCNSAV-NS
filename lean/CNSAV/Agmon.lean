import CNSAV.MorreyBound
import CNSAV.GradientInterpolation

/-! The mass–H² Agmon estimate from first derivatives of a zero extension and the finite-exponent embedding. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l : Plane → ℝ} {X Y : Whole E}
variable {M H₀ D : ℝ}

private theorem balance_scale {m H : ℝ} (hm : 0 < m) (hH : 0 < H) :
    ∃ s : ℝ, 0 < s ∧ m=s^4*H := by
  refine ⟨Real.sqrt (Real.sqrt (m/H)),by positivity,?_⟩
  rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hH.ne']

private theorem scale_gradient {m H g : ℝ} (hp : 0 < s) (hH : 0 < H)
    (he : m=s^4*H) (hg : g^2 ≤ m*H) (hg' : 0 ≤ g) :
    H^((1:ℝ)/2)*g^((1:ℝ)/2) ≤ s*H := by
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  have h : g ≤ s^2*H := by
    apply (sq_le_sq₀ hg' (by positivity)).mp
    exact hg.trans_eq (by rw [he]; ring)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hH.le,Real.sq_sqrt hg']
  exact (mul_le_mul_of_nonneg_left h hH.le).trans_eq (by ring)

/-- On a strong no-slip velocity, the ordinary critical embedding
at order one half suffices for both boundedness and Agmon's product.
The constant is fixed before the velocity and its balancing radius. -/
theorem OrdinaryInterpolation.agmon (a : OrdinaryInterpolation Ω (1/2) C)
    (hc : 0 ≤ C) (hd : TraceDensity Ω) :
    ∃ A : ℝ, strong Ω ≤ bounded Ω ∧
      ∀ u ∈ strong Ω, (normAt 0 u)^2 ≤ A*‖u‖*strongNorm u := by
  obtain ⟨M,hm,hM⟩ := density_fourth
  let D := 2*interpolationCost (1/2) C
  have hD : 0 ≤ D := by unfold D interpolationCost; positivity
  have h₀ := zero_lt_one.trans_le hm
  have h₁ : OrdinaryInterpolation Ω (1-1/2) C := by norm_num; exact a
  have h₂ : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hb (u) (hu : u ∈ strong Ω) := h₁.gradient hc h₂ hu
  refine ⟨(M^2+6*M*D)^2,fun u hu =>
    (bounded_of_four hm hM hu.1 (hb u hu).1 zero_lt_one).1,?_⟩
  intro u hu
  by_cases hx : u=0
  · subst u
    have hz := normAt_smul 0 (0 : Velocity Ω) 0
    simp only [zero_smul,norm_zero,zero_mul] at hz
    simp [hz]
  have hi := norm_pos_iff.mpr hx
  have hH := hi.trans_le (strong_lower u)
  obtain ⟨s,hp,he⟩ := balance_scale hi hH
  have hg := first_bound hd hu (le_refl 1)
  rw [one_mul] at hg
  obtain ⟨hf,ht⟩ := hb u hu
  rw [show (1:ℝ)-1/2=1/2 by norm_num,mul_assoc] at ht
  have ht' := ht.trans (mul_le_mul_of_nonneg_left
    (scale_gradient hp hH he hg (norm_nonneg _)) hD)
  have hsup := (bounded_of_four hm hM hu.1 hf hp).2
  have h₃ : normAt 0 u ≤ (M^2+6*M*D)*s^2*strongNorm u := by
    refine hsup.trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 6*s*M))).trans_eq ?_)
    rw [he]
    field_simp
    ring
  exact (pow_le_pow_left₀ (normAt_nonneg _ _) h₃ 2).trans_eq (by rw [he]; ring)

end CNSAV.Domain
