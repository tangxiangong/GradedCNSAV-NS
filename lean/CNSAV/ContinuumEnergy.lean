import CNSAV.InteriorDensity
import CNSAV.NavierStokes
import CNSAV.PolygonEstimates

/-! Pointwise mass balance on the positive interval and uniqueness of the exact velocity by an integrating factor. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {x : Velocity Ω} {T C s : ℝ} {f k : ℝ → Velocity Ω}

/-- Diagonal cancellation for a bounded solenoidal advector
and a zero-trace transported velocity. -/
theorem zero_work (hu : u ∈ bounded Ω) (hp : u ∈ free Ω) (hv : v ∈ dir Ω) :
    ⟪advect Ω u v,v⟫=0 := by
  linarith only [skew (trace_density Ω) _ hu (helm_fixed.mpr hp) _ hv _ hv]

/-- Exact kinetic-energy derivative at positive times. The solution
need only be mass-continuous at zero. -/
theorem Solution.kinetic (a : Solution x T f) (hs : strong Ω ≤ bounded Ω)
    (ht : s ∈ Ioo (0:ℝ) T) :
    HasDerivAt (fun t => ‖f t‖^2) (-2*‖grad Ω (f s)‖^2) s := by
  have ht' := Ioo_subset_Ioc_self ht
  have h := a.regular _ ht'
  obtain ⟨z,hz,he⟩ := a.equation s ht
  have hm := he _ h.1 (a.incompressible _ ht')
  rw [zero_work (hs h) (a.solenoidal (trace_density Ω) ht') h.1,
    real_inner_self_eq_norm_sq,real_inner_comm (f s) z] at hm
  rw [show -2*‖grad Ω (f s)‖^2=2*⟪f s,z⟫ by linarith only [hm]]
  exact hz.norm_sq

/-- The error test at exponent four uses the gradient of one of
the solutions. It costs one power of the error gradient. -/
theorem four_advect (a : Gagliardo Ω (1/2) C) (hu : u ∈ bounded Ω) (hd : u ∈ dir Ω)
    (v : Velocity Ω) :
    |⟪advect Ω u v,u⟫| ≤ C^2*‖u‖*‖grad Ω v‖*‖grad Ω u‖ := by
  have h₁ := advect_test hu v (w := u) (show (1:ℝ)/2 ∈ Icc (0:ℝ) 1 by norm_num)
    (finite_of_sup hu _)
  rw [show (1:ℝ)-1/2=1/2 by norm_num,mul_right_comm,← sq] at h₁
  have h₂ := (a _ hd).2
  rw [show (1:ℝ)-1/2=1/2 by norm_num,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at h₂
  apply (h₁.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (normAt_nonneg _ _) h₂ 2) (norm_nonneg _))).trans_eq
  rw [mul_pow,mul_pow,Real.sq_sqrt (norm_nonneg _),Real.sq_sqrt (norm_nonneg _)]
  ring

/-- Testing two solutions by their difference does not require
a derivative of either velocity at the initial time. -/
theorem Solution.compare (a : Solution x T f) (b : Solution x T k)
    (hs : strong Ω ≤ bounded Ω) (four : Gagliardo Ω (1/2) C) (ht : s ∈ Ioo (0:ℝ) T) :
    ∃ d, HasDerivAt (fun t => ‖f t-k t‖^2) d s ∧
      d ≤ C^4*‖grad Ω (f s)‖^2*‖f s-k s‖^2 := by
  have ht' := Ioo_subset_Ioc_self ht
  have h := a.regular _ ht'
  have h' := b.regular _ ht'
  let y := f s-k s
  have hd : y ∈ dir Ω := (dir Ω).sub_mem h.1 h'.1
  have hb : y ∈ bounded Ω := hs ((strong Ω).sub_mem h h')
  have hp : divergence Ω y=0 := by
    unfold y
    rw [map_sub,a.incompressible _ ht',b.incompressible _ ht',sub_zero]
  obtain ⟨z,hz,h₁⟩ := a.equation s ht
  obtain ⟨w,hw,h₂⟩ := b.equation s ht
  have he := congrArg₂ (· - ·) (h₁ _ hd hp) (h₂ _ hd hp)
  have hj : ⟪y,z-w⟫+‖grad Ω y‖^2+⟪advect Ω y (f s),y⟫=0 := by
    have hg : grad Ω y=grad Ω (f s)-grad Ω (k s) := map_sub _ _ _
    have ht : advect Ω y (f s)=advect Ω (f s) (f s)-advect Ω (k s) (f s) := by
      unfold y; rw [map_sub,LinearMap.sub_apply]
    have hk := zero_work (hs h') (b.solenoidal (trace_density Ω) ht') hd
    rw [show advect Ω (k s) y=advect Ω (k s) (f s)-advect Ω (k s) (k s) from map_sub _ _ _,
      inner_sub_left] at hk
    rw [real_inner_comm (z-w) y,inner_sub_left z w,← real_inner_self_eq_norm_sq,ht,inner_sub_left (advect Ω (f s) (f s))]
    nth_rw 1 [hg]
    rw [inner_sub_left (grad Ω (f s))]
    dsimp only at he
    linarith only [he,hk]
  refine ⟨_,(hz.sub hw).norm_sq,?_⟩
  have hh := (neg_le_abs _).trans (four_advect four hb hd (f s))
  change 2*⟪y,z-w⟫ ≤ _*‖y‖^2
  linarith only [hh,hj,sq_nonneg (C^2*‖y‖*‖grad Ω (f s)‖-‖grad Ω y‖),sq_nonneg ‖grad Ω y‖]

end CNSAV.Domain
