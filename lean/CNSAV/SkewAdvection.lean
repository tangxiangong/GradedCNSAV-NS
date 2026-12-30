import CNSAV.WeakParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Weak skewness of the pointwise transport term. Apply Helmholtz
orthogonality to an ordinary scalar product of two smooth tests,
then use no-slip density in both slots. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}

/-- The scalar product of smooth compactly supported fields is
a compactly supported smooth scalar. -/
theorem Test.dot (hf : Test Ω f) (hk : Test Ω k) :
    Test Ω (fun z => ⟪f z,k z⟫) :=
  hf.transfer (hf.smooth.inner ℝ hk.smooth) (by intro z hz; rw [hz,inner_zero_left])

/-- Pointwise product rule in Cartesian coordinates. -/
theorem transport_product (hf : ContDiff ℝ ∞ f) (hk : ContDiff ℝ ∞ k) (x y : Plane) :
    ⟪multiply y (jacobian f x),k x⟫+⟪multiply y (jacobian k x),f x⟫=
      ⟪y,nabla (fun z => ⟪f z,k z⟫) x⟫ := by
  have h (a b : Plane) : ⟪a,b⟫=a 0*b 0+a 1*b 1 := by
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    simp [mul_comm]
  have hd := hf.differentiable (by simp) x
  have he := hk.differentiable (by simp) x
  rw [h,h,h,nabla_apply,nabla_apply,fderiv_inner_apply ℝ hd he,fderiv_inner_apply ℝ hd he]
  simp only [h,multiply_apply,jacobian_apply]
  ring

/-- The advector has zero normal flux and is weakly divergence-free,
so both placements of the derivative add to zero on smooth fields. -/
theorem skew_smooth (hu : u ∈ bounded Ω) (hp : u ∈ free Ω)
    (hv : v ∈ core Ω Plane) (hw : w ∈ core Ω Plane) :
    ⟪advect Ω u v,w⟫= -⟪advect Ω u w,v⟫ := by
  obtain ⟨f,hf,rfl⟩ := core_rep hv
  obtain ⟨k,hk,rfl⟩ := core_rep hw
  have ht := hf.dot hk
  have hz := free_iff.mp hp ht.mass ⟨_,ht.scalar_grad false⟩
  rw [ht.gradQ,L2.inner_def] at hz
  apply eq_neg_of_add_eq_zero_left
  rw [L2.inner_def,L2.inner_def,← integral_add
    (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)]
  refine (integral_congr_ae ?_).trans hz
  have hf' := advect_ae hu hf.mass
  have hk' := advect_ae hu hk.mass
  rw [hf.grad] at hf'
  rw [hk.grad] at hk'
  filter_upwards [hf',hk',hf.mass_ae,hk.mass_ae,hf.jacobian.mass_ae,hk.jacobian.mass_ae,
    ht.nabla.mass_ae] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  exact transport_product hf.smooth hk.smooth x (u x)

/-- Strong convergence of gradients gives convergence of the
transported velocities for a fixed bounded advector. -/
theorem advect_limit (hu : u ∈ bounded Ω) {a : ℕ → Velocity Ω}
    (ha : Tendsto (fun n => grad Ω (a n)) atTop (𝓝 (grad Ω v))) :
    Tendsto (fun n => advect Ω u (a n)) atTop (𝓝 (advect Ω u v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at ha ⊢
  have he := ha.const_mul (normAt 0 u)
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => norm_nonneg _) (fun n => ?_)
  simpa only [map_sub] using advect_mass hu (a n-v)

/-- Skewness with the exact H¹₀ test spaces, for use with every
continuously solenoidal RT advector. -/
theorem skew (hd : TraceDensity Ω) : SkewLaw (helm Ω) := by
  intro u hu hp v hv w hw
  obtain ⟨a,ha,h₁,h₂⟩ := hd v hv
  obtain ⟨b,hb,h₃,h₄⟩ := hd w hw
  have ht : Tendsto (fun n => ⟪advect Ω u (a n),b n⟫) atTop (𝓝 ⟪advect Ω u v,w⟫) :=
    (advect_limit hu h₂).inner h₃
  have ht' : Tendsto (fun n => ⟪advect Ω u (b n),a n⟫) atTop (𝓝 ⟪advect Ω u w,v⟫) :=
    (advect_limit hu h₄).inner h₁
  exact tendsto_nhds_unique ht (ht'.neg.congr
    (fun n => (skew_smooth hu (helm_fixed.mp hp) (ha n) (hb n)).symm))

end CNSAV.Domain
