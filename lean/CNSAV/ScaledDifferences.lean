import CNSAV.Triangles
import CNSAV.Gluing

/-! Scaling the two-point density on each affine image of the
reference triangle. The diagonal is treated separately so that
all denominator estimates use strictly positive distances. -/

namespace CNSAV.FEM
open Set MeasureTheory
open scoped BigOperators

variable {Y : Type*} [NormedAddCommGroup Y] {r h A : ℝ} {n : ℕ}
variable {T : Triangle} {u : Plane → Y}

/-- Mass integral of the squared norm of a plane field. -/
noncomputable def massSq (u : Plane → Y) := ∫ x, ‖u x‖^2

/-- Nonnegativity of every squared mass integral. -/
theorem massSq_nonneg (u : Plane → Y) : 0 ≤ massSq u :=
  integral_nonneg (fun _ => sq_nonneg _)

/-- The mass scales by exactly the Jacobian of the affine map. -/
theorem Triangle.mass (T : Triangle) (u : Plane → Y) :
    massSq u=T.jac*massSq (u ∘ T.map) := T.integral _

/-- Integrability of an affine pullback, by change of variables. -/
theorem Triangle.integrable (T : Triangle) {g : Plane → ℝ} (hg : Integrable g) :
    Integrable (g ∘ T.map) := by
  have e := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (volume : Measure Plane)
    MeasurableSet.univ (fun x _ => (T.derivative x).hasFDerivWithinAt) T.bijective.1.injOn g
  rw [image_univ,T.bijective.2.range_eq,integrableOn_univ,integrableOn_univ] at e
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr T.jac_pos.ne') _).mp (e.mp hg)

/-- A factor of the reciprocal singular value for each power of the
distance between two distinct points. -/
theorem Triangle.Shape.kernel (s : T.Shape h A) (hr : 0 < r) (u : Plane → Y)
    (p : Plane × Plane) :
    differences r u (T.pairMap p) ≤ (A/h)^(2+2*r)*differences r (u ∘ T.map) p := by
  obtain ⟨x,y⟩ := p
  have ha := zero_lt_one.trans_le s.one
  have ht := s.pos
  change ‖u (T.map x)-u (T.map y)‖^2/‖T.map x-T.map y‖^(2+2*r) ≤
    (A/h)^(2+2*r)*(‖u (T.map x)-u (T.map y)‖^2/‖x-y‖^(2+2*r))
  by_cases he : x=y
  · subst y; simp
  have hp := norm_sub_pos_iff.mpr he
  have h₁ := Real.rpow_le_rpow (show 0 ≤ h/A*‖x-y‖ by positivity) (s.lower x y)
    (show 0 ≤ 2+2*r by positivity)
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h₁).trans_eq
  rw [Real.mul_rpow (by positivity) hp.le,Real.div_rpow ht.le ha.le,Real.div_rpow ha.le ht.le]
  field_simp

variable [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]

/-- Pulling a fractional seminorm to the reference triangle gives
two area factors and one distance factor. -/
theorem Triangle.Shape.pull (s : T.Shape h A) (hr : 0 < r) (hm : Measurable u)
    (hi : Integrable (differences r (u ∘ T.map))) :
    Integrable (differences r u) ∧
    seminormSq r u ≤ T.jac^2*(A/h)^(2+2*r)*seminormSq r (u ∘ T.map) := by
  have hT : Measurable T.pairMap := by
    have h : Continuous T.map := T.frame.continuous.add continuous_const
    exact (h.prodMap h).measurable
  have ha := zero_lt_one.trans_le s.one
  have ht := s.pos
  have h₁ := hi.const_mul ((A/h)^(2+2*r))
  have h₂ : Integrable (fun p => differences r u (T.pairMap p)) := by
    apply h₁.mono' ((differences_measurable hm r).comp hT).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      rw [Function.comp_apply,Real.norm_of_nonneg (show 0 ≤ differences r u (T.pairMap p) by
        unfold differences; positivity)]
      exact s.kernel hr u p
  refine ⟨T.pair_integrable h₂,?_⟩
  have h := integral_mono h₂ h₁ (s.kernel hr u)
  rw [integral_const_mul] at h
  rw [seminormSq,T.pair_integral,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

end CNSAV.FEM
