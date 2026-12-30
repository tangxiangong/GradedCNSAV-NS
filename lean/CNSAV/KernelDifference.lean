import CNSAV.ProbabilityKernel
import CNSAV.PlaneDensity

/-! First-order approximation from the L² translation modulus. -/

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
variable {R : ℝ} [CompleteSpace E] (a : Mollifier s k)
include a

/-- The pointwise convolution error is a kernel average of translation
differences. This representation uses the actual unit mass. -/
theorem Mollifier.difference_integral (X : Whole E) (z : Plane) :
    (∫ p, k p • (X z-X (z-p)))=X z-convolve k X z := by
  simp only [smul_sub]
  rw [integral_sub (a.integrable.smul_const _) (a.at_point X z),integral_smul_const,a.unit,
    one_smul,convolve_apply]

/-- Averaging preserves a uniform bound on the translation error
over the support of the kernel. -/
theorem Mollifier.difference (X : Whole E) (hR : 0 ≤ R)
    (h : ∀ p, ‖p‖ ≤ s → ‖X-shift E p X‖ ≤ R) :
    ‖X-a.mass X‖ ≤ R := by
  let F := fun (p z : Plane) => X z-X (z-p)
  have hm (p) : MemLp (F p) 2 volume :=
    (Lp.memLp X).sub ((Lp.memLp X).comp_measurePreserving (measurePreserving_sub_right volume p))
  have hb (p : Plane) (hp : k p ≠ 0) : ‖(hm p).toLp _‖ ≤ R := by
    have he : (hm p).toLp _=X-shift E (-p) X := by
      apply Lp.ext
      refine (hm p).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm)
      filter_upwards [shift_ae (-p) X] with z hz
      simp only [F,Pi.sub_apply,hz,sub_eq_add_neg]
    rw [he]
    exact h _ (by rw [norm_neg]; exact a.radius p hp)
  have hf : StronglyMeasurable (Function.uncurry F) :=
    ((Lp.stronglyMeasurable X).comp_measurable measurable_snd).sub
      ((Lp.stronglyMeasurable X).comp_measurable (measurable_snd.sub measurable_fst))
  have hi (z) : Integrable (fun p => k p • F p z) := by
    simp only [F,smul_sub]
    exact (a.integrable.smul_const _).sub (a.at_point X z)
  obtain ⟨b,he⟩ := kernel_young a.integrable a.smooth.continuous.stronglyMeasurable
    hf hm hb hi hR
  have h₁ : X-a.mass X=b.toLp _ := by
    apply Lp.ext
    refine (Lp.coeFn_sub _ _).trans (EventuallyEq.trans ?_ b.coeFn_toLp.symm)
    filter_upwards [a.mass_ae X] with z hz
    rw [Pi.sub_apply,hz]
    exact (a.difference_integral X z).symm
  rw [h₁]
  change _ ≤ weight k*R at he
  rwa [a.weight_one,one_mul] at he

omit [CompleteSpace E] in
/-- Smooth translation estimate averaged over the positive kernel. -/
theorem Mollifier.smooth_difference (hp : 0 < s) (hx : x ∈ planeSmooth) :
    ‖x-a.mass x‖ ≤ s*‖wholeGradient x‖ := by
  apply a.difference _ (by positivity)
  intro p h
  exact (shift_smooth_bound hx p).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

omit [CompleteSpace E] in
/-- Translation estimate for all H¹ fields, assuming density in
the whole-plane first-order class. -/
theorem Mollifier.first_difference (b : Core wholeFirst planeSmooth)
    (hp : 0 < s) (hx : x ∈ wholeFirst.space) : ‖x-a.mass x‖ ≤ s*‖wholeGradient x‖ := by
  apply a.difference _ (by positivity)
  intro p h
  exact (shift_bound b hx p).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

omit [CompleteSpace E] in
/-- The mollifier contracts mass on every target Hilbert space. -/
theorem Mollifier.contraction (X : Whole E) : ‖a.mass X‖ ≤ ‖X‖ := by
  simpa only [a.weight_one,one_mul] using a.bound X

end CNSAV.Domain
