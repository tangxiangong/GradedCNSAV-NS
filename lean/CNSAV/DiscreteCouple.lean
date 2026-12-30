import CNSAV.Couples
import CNSAV.Normalized

/-! The two discrete endpoint couples in the same form as the
continuous interpolation problems. The infimum is attained and its
integral is exactly the squared norm used by the three energy tests. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}
open MeasureTheory

/-- The discrete couple at orders ℓ and ℓ+1. -/
noncomputable def orders (ℓ : ℝ) : Couple V where
  high := ⊤
  lo v := ‖power J ℓ v‖
  hi v := ‖power J (ℓ+1) v‖

/-- Exact K-functional of the discrete couple. -/
theorem orders_key (ℓ d : ℝ) (v : V) :
    (orders J ℓ).key v d=ksq J ℓ d v := by
  apply le_antisymm
  · exact ((orders J ℓ).trial_le v (z := minimizer J d v) (Submodule.mem_top) d).trans_eq
      (attained J ℓ d v)
  · exact (orders J ℓ).lower v (fun w _ => minimum J ℓ d v w)

/-- The discrete interpolation budget is attained with equality. -/
theorem budget (ℓ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (v : V) :
    (orders J ℓ).Budget v r ‖fractional J ℓ r v‖ := by
  have he : (orders J ℓ).integrand v r=fun d => weight r d*ksq J ℓ d v :=
    funext (fun d => by rw [Couple.integrand,orders_key])
  rw [Couple.Budget,he]
  exact ⟨k_integrable J ℓ hr v,(fractional_sq J ℓ hr v).symm.le⟩

/-- Convert a comparison of K integrals to the normalized discrete norm. -/
theorem from_budget (ℓ : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) (v : V) (hc : 0 ≤ c)
    (b : (orders J ℓ).Budget v r c) : ‖fractional J ℓ r v‖ ≤ c := by
  apply (sq_le_sq₀ (norm_nonneg _) hc).mp
  rw [fractional_sq J ℓ hr]
  simpa only [Couple.integrand,orders_key] using b.2

/-- At order zero the trial is a mass distance plus a weighted
Dirichlet cost. -/
theorem orders_zero (d : ℝ) (v w : V) :
    (orders J 0).cost v d w=‖v-w‖^2+d^2*‖J.symm w‖^2 := by
  simp [Couple.cost,orders]

/-- At order one the upper endpoint is the Stokes image. -/
theorem orders_one (d : ℝ) (v w : V) :
    (orders J 1).cost v d w=‖J.symm (v-w)‖^2+d^2*‖stokesOperator J w‖^2 := by
  simp [Couple.cost,orders,one_add_one_eq_two]

end CNSAV.Scale
