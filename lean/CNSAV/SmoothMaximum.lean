import CNSAV.DoubleSmoothing
import CNSAV.CellMeasure

/-! Pointwise estimates for positive plane averages in the two mass exponents. -/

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

omit [NormedSpace ℝ E] in
/-- A reflected bounded kernel can concentrate an integrable nonnegative
density by at most its pointwise bound. -/
theorem reflected_bound {F : E → ℝ} (h : Integrable (fun p => F (X p)))
    (hf : ∀ x, 0 ≤ F x) (hm : ∀ p, ‖k p‖ ≤ M) (hi : Kernel k) (t : Plane) :
    Integrable (fun p => ‖k p‖*F (X (t-p))) ∧
    (∫ p, ‖k p‖*F (X (t-p))) ≤ M*(∫ p, F (X p)) := by
  have h₁ : MeasurePreserving (fun p => t-p) volume volume := by
    simp only [sub_eq_add_neg]
    exact (measurePreserving_add_left volume t).comp (Measure.measurePreserving_neg volume)
  have h₂ : Integrable (fun p => M*F (X (t-p))) :=
    (h₁.integrable_comp_of_integrable h).const_mul _
  have he (p : Plane) : ‖k p‖*F (X (t-p)) ≤ M*F (X (t-p)) :=
    mul_le_mul_of_nonneg_right (hm _) (hf _)
  have hj : Integrable (fun p => ‖k p‖*F (X (t-p))) := by
    apply Integrable.mono' h₂ (hi.integrable.norm.1.mul
      (h₁.integrable_comp_of_integrable h).1)
    exact Eventually.of_forall fun p => (Real.norm_of_nonneg
      (mul_nonneg (norm_nonneg _) (hf _))).le.trans (he p)
  exact ⟨hj,(integral_mono hj h₂ he).trans_eq (by
    rw [integral_const_mul,integral_sub_left_eq_self (fun p => F (X p)) volume t])⟩

/-- Cauchy–Schwarz with a probability density gives an L² to
pointwise bound at every point of the plane. -/
theorem Mollifier.pointwise_two (a : Mollifier s k) (hm : ∀ p, ‖k p‖ ≤ M)
    (X : Whole E) (t : Plane) : ‖convolve k X t‖^2 ≤ M*‖X‖^2 := by
  obtain ⟨hi,he⟩ := reflected_bound (X := X) (F := fun z => ‖z‖^2)
    (mass_integrable (Lp.memLp X)) (fun _ => sq_nonneg _) hm a.toKernel t
  have h := weighted_square (u := fun p => X (t-p)) a.integrable (a.at_point X t) hi
  have hw : (∫ p, ‖k p‖)=1 := a.weight_one
  rw [hw,one_mul] at h
  have hx := l2_square (Lp.memLp X)
  rw [Lp.toLp_coeFn] at hx
  rw [convolve_apply,hx]
  exact h.trans he

/-- Applying the same weighted square inequality once more gives
the L⁴ to pointwise estimate, without any differentiability of X. -/
theorem Mollifier.pointwise_four (a : Mollifier s k) (hm : ∀ p, ‖k p‖ ≤ M)
    (X : Whole E) (hX : Integrable (fun z => ‖X z‖^4)) (t : Plane) :
    ‖convolve k X t‖^4 ≤ M*∫ p, ‖X p‖^4 := by
  obtain ⟨hi,_⟩ := reflected_bound (X := X) (F := fun z => ‖z‖^2)
    (mass_integrable (Lp.memLp X)) (fun _ => sq_nonneg _) hm a.toKernel t
  obtain ⟨hj,he⟩ := reflected_bound (X := X) (F := fun z => ‖z‖^4)
    hX (fun _ => by positivity) hm a.toKernel t
  have h := weighted_square (u := fun p => X (t-p)) a.integrable (a.at_point X t) hi
  have hw : (∫ p, ‖k p‖)=1 := a.weight_one
  rw [hw,one_mul] at h
  have h₂ := weighted_square (k := fun p => ‖k p‖) (u := fun p => ‖X (t-p)‖^2)
    a.integrable.norm hi (by simpa only [Real.norm_of_nonneg (sq_nonneg _),norm_norm,
      ← pow_mul,show (2:ℕ)*2=4 by decide] using hj)
  simp only [smul_eq_mul,norm_norm,Real.norm_of_nonneg (sq_nonneg _),← pow_mul,
    show (2:ℕ)*2=4 by decide,hw,one_mul] at h₂
  rw [convolve_apply,show (4:ℕ)=2*2 by decide,pow_mul]
  rw [Real.norm_of_nonneg ((sq_nonneg _).trans h)] at h₂
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans (h₂.trans he)

end CNSAV.Domain
