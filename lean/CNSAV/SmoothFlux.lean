import CNSAV.SimplexBoundary
import CNSAV.CellDivergence

/-! Divergence theorem on any affine triangle for a smooth ambient vector field. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
variable {i j m n : ℕ} {x y a b : ℝ} {φ ψ : Plane → ℝ} {T : Triangle}
open Domain
variable {u v w : Plane} {f : Plane → Plane} {l : Fin 3}

/-- The integral of a physical directional derivative. -/
theorem Triangle.boundary_derivative (T : Triangle) (hφ : ContDiff ℝ ∞ φ) (w : Plane) :
    (∫ z in interior T.cell, fderiv ℝ φ z w)=
      ∑ j, ⟪w,T.normal j⟫*(∫ t in (0:ℝ)..1, φ (T.point j t)) := by
  have hm : ContDiff ℝ ∞ T.map := T.frame.toContinuousLinearMap.contDiff.add contDiff_const
  have he (x) : fderiv ℝ (φ ∘ T.map) x (T.frame.symm w)=fderiv ℝ φ (T.map x) w := by
    rw [((hφ.differentiable (by simp) _).hasFDerivAt.comp x (T.derivative x)).fderiv,
      ContinuousLinearMap.comp_apply]
    exact congrArg _ (T.frame.apply_symm_apply _)
  rw [T.cell_integral]
  simp_rw [← he,simplex_boundary (hφ.comp hm),smul_eq_mul,Finset.mul_sum,
    T.normal_dot,T.point_eq,mul_assoc]
  rfl

/-- Edge integral of an outward flux in the unit parametrization. -/
noncomputable def edgeFlux (T : Triangle) (f : Plane → Plane) (j : Fin 3) :=
  ∫ t in (0:ℝ)..1, ⟪f (T.point j t),T.normal j⟫

/-- The smooth divergence formula has no orientation assumption. -/
theorem smooth_flux (T : Triangle) (hf : ContDiff ℝ ∞ f) :
    (∫ z in interior T.cell, divPoint f z)=∑ j, edgeFlux T f j := by
  let F (i : Fin 2) (x : Plane) := f x i
  have hc (i : Fin 2) : ContDiff ℝ ∞ (F i) := (contDiff_piLp _).mp hf _
  have hi (i : Fin 2) : IntegrableOn (fun z => fderiv ℝ (F i) z (axis i))
      (interior T.cell) volume :=
    ((((hc i).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      |>.integrableOn_compact T.compact).mono_set interior_subset
  have he (x : Plane) : divPoint f x=fderiv ℝ (F 0) x (axis 0)+fderiv ℝ (F 1) x (axis 1) := by
    unfold F
    rw [component_derivative hf,component_derivative hf,divPoint]
  simp_rw [he]
  rw [integral_add (hi 0) (hi 1),T.boundary_derivative (hc 0),T.boundary_derivative (hc 1),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have ht (i : Fin 2) :
      IntervalIntegrable (fun t => ⟪axis i,T.normal j⟫*F i (T.point j t)) volume 0 1 :=
    (continuous_const.mul ((hc i).continuous.comp (T.point_continuous j))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ht 0) (ht 1)]
  unfold edgeFlux
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [F]
  rw [mul_comm ⟪_,_⟫,mul_comm ⟪_,_⟫,← real_inner_smul_left,← real_inner_smul_left,
    ← inner_add_left,axis_expansion]

end CNSAV.FEM
