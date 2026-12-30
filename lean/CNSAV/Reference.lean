import CNSAV.GalerkinFlow
import CNSAV.ErrorEquation
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Global finite-dimensional flow and normalized time integrals. The samples
in the time error equation are taken from the same solution as both means. -/

namespace CNSAV.Paper
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

section Mean
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Bochner mean of a curve over the interval starting at node n. -/
noncomputable def meanAt (t : ℕ → ℝ) (u : ℝ → V) (n : ℕ) : V :=
  (t (n+1)-t n)⁻¹ • ∫ x in (t n)..(t (n+1)), u x

/-- Midpoint sample on the interval ending at node i. -/
noncomputable def midAt (t : ℕ → ℝ) (u : ℝ → V) (i : ℕ) : V :=
  u ((t (i-1)+t i)/2)

variable {t : ℕ → ℝ} {n : ℕ}

omit [CompleteSpace V] in
/-- Undo normalization on a positive time interval. -/
theorem meanAt_integral (u : ℝ → V) (hi : t n < t (n+1)) :
    (∫ x in (t n)..(t (n+1)), u x) = (t (n+1)-t n) • meanAt t u n := by
  rw [meanAt,smul_inv_smul₀ (sub_pos.mpr hi).ne']

/-- Apply a bounded linear map before integration, in particular the
Dirichlet identification or the discrete Stokes operator. -/
theorem meanAt_map (A : V →L[ℝ] E) {u : ℝ → V} (hu : Continuous u) (hi : t n < t (n+1)) :
    (∫ x in (t n)..(t (n+1)), A (u x)) = (t (n+1)-t n) • A (meanAt t u n) := by
  rw [A.intervalIntegral_comp_comm (hu.intervalIntegrable _ _),meanAt_integral u hi,map_smul]

omit [CompleteSpace V] in
/-- A uniform bound on the integrand also bounds its normalized mean. -/
theorem meanAt_norm {u : ℝ → V} {C : ℝ} (hi : t n < t (n+1))
    (bound : ∀ x ∈ Icc (t n) (t (n+1)), ‖u x‖ ≤ C) : ‖meanAt t u n‖ ≤ C := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := t n) (b := t (n+1))
    (f := u) (C := C) (fun x hx => by
      rw [uIoc_of_le hi.le] at hx
      exact bound x (Ioc_subset_Icc_self hx))
  have hp := sub_pos.mpr hi
  rw [meanAt_integral u hi,norm_smul,Real.norm_eq_abs,abs_of_pos hp,mul_comm C] at h
  exact le_of_mul_le_mul_left h hp

end Mean

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Galerkin solution in the mass space with positive stiffness and the
prescribed mass projection at zero. The equation holds at every real time
for each fixed mesh. Only forward estimates will be used uniformly. -/
structure Flow (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (u₀ : V) (u : ℝ → V) : Prop where
  /-- Projected initial velocity. -/
  initial : u 0 = u₀
  /-- Skew convection with the projected advecting field. -/
  skew : ∀ v w, ⟪B v w,w⟫ = 0
  /-- Semidiscrete ODE in the solenoidal space. -/
  ode : ∀ s, HasDerivAt u (-stokesOperator J (u s)-B (u s) (u s)) s

namespace Flow

/-- Global existence and uniqueness follow from the polynomial vector
field and the finite-escape estimate for each individual spatial space. -/
theorem exists_unique [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] V) (skew : ∀ v w, ⟪B v w,w⟫=0) (u₀ : V) :
    ∃! u, Flow J B u₀ u := by
  have pos v : 0 ≤ ⟪stokesOperator J v,v⟫ := by rw [stokesOperator_energy]; positivity
  have safe := galerkins_no_finite_escape (stokesOperator J) B u₀ pos (fun v => skew v v)
  have smooth : ContDiff ℝ ∞ (fun v => -stokesOperator J v-B v v) :=
    (stokesOperator J).contDiff.neg.sub (B.contDiff.clm_apply contDiff_id)
  obtain ⟨u,⟨init,ode⟩,uniq⟩ := finite_ode_continuation _ _ smooth safe
  exact ⟨u,⟨init,skew,ode⟩,fun v hv => uniq v ⟨hv.initial,hv.ode⟩⟩

variable {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u : ℝ → V}
    (f : Flow J B u₀ u)
include f

/-- Continuity, including the value at zero, from the differential equation. -/
theorem cont : Continuous u := continuous_iff_continuousAt.mpr fun x => (f.ode x).continuousAt

/-- Bootstrap smoothness at fixed h by differentiating the polynomial right side. -/
theorem smooth : ContDiff ℝ ∞ u := by
  have eq : deriv u = fun x => -stokesOperator J (u x)-B (u x) (u x) :=
    funext fun x => (f.ode x).deriv
  rw [contDiff_infty]
  intro m
  induction m with
  | zero => simpa using f.cont
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,eq]
    exact ⟨fun s => (f.ode s).differentiableAt, by simp,
      ((stokesOperator J).contDiff.comp ih).neg.sub ((B.contDiff.comp ih).clm_apply ih)⟩

/-- The next iterated derivative differentiates the preceding one at every time. -/
theorem derivative (m : ℕ) (s : ℝ) :
    HasDerivAt (iteratedDeriv m u) (iteratedDeriv (m+1) u s) s := by
  rw [iteratedDeriv_succ]
  exact ((contDiff_infty.mp f.smooth (m+1)).differentiable_iteratedDeriv m
    (Nat.cast_lt.mpr (Nat.lt_succ_self m)) s).hasDerivAt

/-- Differential kinetic energy equality without a mesh-dependent coefficient. -/
theorem kinetic (s : ℝ) :
    HasDerivAt (fun x => ‖u x‖^2) (-2*‖J.symm (u s)‖^2) s := by
  have h := (f.ode s).norm_sq
  rw [real_inner_comm,inner_sub_left,inner_neg_left,f.skew,stokesOperator_energy,
    sub_zero,mul_neg,← neg_mul] at h
  exact h

/-- The exact energy identity on every forward time interval from zero. -/
theorem energy (s : ℝ) :
    ‖u s‖^2+2*(∫ x in (0:ℝ)..s, ‖J.symm (u x)‖^2) = ‖u₀‖^2 := by
  have hi := (((J.symm.continuous.comp f.cont).norm.pow 2).intervalIntegrable 0 s
    (μ := volume)).const_mul (-2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => f.kinetic x) hi
  rw [intervalIntegral.integral_const_mul,f.initial] at h
  linarith only [h]

/-- Pointwise contractivity of the reference velocity relative to the projected datum. -/
theorem mass {s : ℝ} (hs : 0 ≤ s) : ‖u s‖ ≤ ‖u₀‖ := by
  have hi := intervalIntegral.integral_nonneg (μ := volume) (f := fun x => ‖J.symm (u x)‖^2)
    hs (fun _ _ => sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [f.energy s,hi]

/-- Integrating the Galerkin ODE yields the reference equation on an actual
step. Both normalized means are determined by the same solution. -/
theorem integrated {t : ℕ → ℝ} {n : ℕ} (hi : t n < t (n+1)) :
    Integrated J t (u ∘ t) (meanAt t u) (meanAt t (fun x => B (u x) (u x))) n := by
  have hA := ((stokesOperator J).continuous.comp f.cont).intervalIntegrable (t n) (t (n+1))
    (μ := volume)
  have hB := ((B.continuous.comp f.cont).clm_apply f.cont).intervalIntegrable (t n) (t (n+1))
    (μ := volume)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => f.ode x) (hA.neg.sub hB)
  change (∫ x in (t n)..(t (n+1)), -stokesOperator J (u x)-B (u x) (u x)) = _ at eq
  erw [intervalIntegral.integral_sub hA.neg hB,intervalIntegral.integral_neg,
      meanAt_map (stokesOperator J) f.cont hi,
      meanAt_integral (fun x => B (u x) (u x)) hi] at eq
  rw [Integrated,Function.comp_apply,Function.comp_apply,← eq,smul_add]
  abel

end Flow
end CNSAV.Paper
