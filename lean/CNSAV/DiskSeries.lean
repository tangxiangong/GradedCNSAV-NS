import CNSAV.InteriorDisks

/-! The rough initial field as an absolutely summable series
in the fixed solenoidal mass space. Localization is first proved on
the finite partial sums and then passed through the L² limit. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {c d : Plane} {r s : ℝ}
variable (B : Radii Ω) {m n : ℕ} {a : ℝ}

/-- Place a fixed profile in the nth interior disk. -/
noncomputable def Profile.disk (hf : Profile f) (B : Radii Ω) (n : ℕ) :=
  (hf.test (radius_pos B n) (disk_inside B n)).mass

/-- The nth mass-weighted term, before the final small scaling. -/
noncomputable def Profile.term (hf : Profile f) (B : Radii Ω) (n : ℕ) :=
  (amplitude n/diskRadius B n) • hf.disk B n

/-- The norm of each term is independent of the tiny radius. -/
theorem Profile.term_size (hf : Profile f) (n : ℕ) :
    ‖hf.term B n‖=amplitude n*planeSize f := by
  rw [term,disk,norm_smul,hf.mass (radius_pos B n) (disk_inside B n),Real.norm_eq_abs,
    abs_of_pos (div_pos (amplitude_pos n) (radius_pos B n)),← mul_assoc,
    div_mul_cancel₀ _ (radius_pos B n).ne']

/-- Summability holds in L² without using any derivative of the sum. -/
theorem Profile.summable (hf : Profile f) : Summable (hf.term B) := by
  apply Summable.of_norm
  simp_rw [hf.term_size B]
  exact amplitude_summable.mul_right _

/-- The datum before reduction of its norm. -/
noncomputable def Profile.series (hf : Profile f) (B : Radii Ω) := ∑' n, hf.term B n

/-- The sum remains divergence free with vanishing normal trace.
No H¹ estimate of its partial sums is used. -/
theorem Profile.series_free (hf : Profile f) (hd : TraceDensity Ω) :
    hf.series B ∈ Domain.free Ω := by
  apply (gradients Ω).isClosed_orthogonal.mem_of_tendsto (hf.summable B).hasSum
  filter_upwards with I
  exact (Domain.free Ω).sum_mem (fun n _ => (Domain.free Ω).smul_mem _
    (hf.free (radius_pos B n) (disk_inside B n) hd))

/-- Each compressed test has a bounded gradient, with a bound
that may depend on its own disk. -/
theorem Profile.disk_gradient (hf : Profile f) (n : ℕ) :
    grad Ω (hf.disk B n) ∈ finiteAt Ω Tensor 0 :=
  core_gradient (hf.test (radius_pos B n) (disk_inside B n)).member

/-- The velocity representative vanishes outside its own disk. -/
theorem Profile.term_support (hf : Profile f) (n : ℕ) :
    ∀ᵐ x, x ∉ ball (diskCenter B n) (diskRadius B n) → rep (hf.term B n) x=0 := by
  have h := hf.test (radius_pos B n) (disk_inside B n)
  filter_upwards [rep_smul (amplitude n/diskRadius B n) (hf.disk B n),h.representative]
    with x hx he hn
  have hz : compress (diskCenter B n) (diskRadius B n) f x=0 := by
    by_contra hne
    exact hn (hf.support _ (radius_pos B n) (subset_closure hne))
  rw [term,hx,Pi.smul_apply,disk,he,hz,smul_zero]

/-- The weak Jacobian representative also vanishes outside its disk. -/
theorem Profile.gradient_support (hf : Profile f) (n : ℕ) :
    ∀ᵐ x, x ∉ ball (diskCenter B n) (diskRadius B n) → rep (grad Ω (hf.disk B n)) x=0 := by
  have h := hf.test (radius_pos B n) (disk_inside B n)
  rw [disk,h.grad]
  filter_upwards [h.jacobian.representative] with x hx hn
  have hz : fderiv ℝ (compress (diskCenter B n) (diskRadius B n) f) x=0 := by
    by_contra hne
    exact hn (hf.support _ (radius_pos B n) (support_fderiv_subset ℝ hne))
  rw [hx]
  ext ⟨i,j⟩
  simp [hz]

/-- Pairing a term with a test on another disk gives zero in
either velocity slot. -/
theorem Profile.disjoint_pair (hf : Profile f) (hk : Profile k) (hm : m ≠ n)
    (u : Velocity Ω) : weakLoad (hf.term B m) u (hk.disk B n)=0 ∧
      weakLoad u (hf.term B m) (hk.disk B n)=0 := by
  constructor <;> rw [weakLoad_integral (hk.disk_gradient B n),neg_eq_zero] <;>
    apply integral_eq_zero_of_ae <;>
    filter_upwards [hf.term_support B m,hk.gradient_support B n] with x hx hy
  · by_cases h : x ∈ ball (diskCenter B m) (diskRadius B m)
    · rw [hy (Set.disjoint_left.mp (disks_disjoint B hm) h)]
      exact (congrArg (fun w => ⟪w,rep u x⟫) (map_zero (action _))).trans (inner_zero_left _)
    · rw [hx h]
      change ⟪action 0 _,_⟫=0
      rw [map_zero,ContinuousLinearMap.zero_apply,inner_zero_left]
  · by_cases h : x ∈ ball (diskCenter B m) (diskRadius B m)
    · rw [hy (Set.disjoint_left.mp (disks_disjoint B hm) h)]
      change ⟪action _ 0,_⟫=0
      rw [map_zero,inner_zero_left]
    · rw [hx h,inner_zero_right]
      rfl

end CNSAV.Domain
