import CNSAV.SmallReference

/-! Smallness on an initial interval chosen before either discretization.
The same comparison with a smooth field controls the solution in mass,
its time-integrated dissipation and the two weighted supremum norms. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

variable {m : ℝ → ℝ} {s : ℝ}

/-- Mass radius for a prescribed weighted supremum norm tolerance δ. -/
noncomputable def massRadius (K R δ : ℝ) :=
  min 1 (δ^2/(4*K*(|Flow.pointCap 2 K R|+1)+1))

/-- Duration for the semidiscrete comparison at tolerance δ. -/
noncomputable def initialTime (K R δ : ℝ) (m : ℝ → ℝ) :=
  let r := massRadius K R δ
  let A := max 1 (max (max (m r) (2*(m r)^2)) (referenceCost K R (m r)))
  min 1 ((r^2/A)^2)

/-- Uniform positive duration independent of the mesh. -/
theorem initialTime_pos (hK : 1 ≤ K) (hδ : 0 < δ) (R : ℝ) (m : ℝ → ℝ) :
    0 < initialTime K R δ m := by
  unfold initialTime massRadius
  dsimp only
  positivity

/-- Approximate the fixed datum before setting the time window. The
spatial mesh may then be chosen freely. -/
theorem semidiscrete_small (sp : VelocityEstimates J B Z K) (init : ‖u₀‖^2 ≤ R)
    (app : Approximable J B Z L u₀ m) (f : Flow J B u₀ u)
    (hδ : 0 < δ) (hs : 0 < s) (ht : s ≤ initialTime K R δ m) :
    Real.sqrt s*Z (u s) ≤ δ ∧
    (∫ x in (0:ℝ)..s, ‖J.symm (u x)‖^2) ≤ (massRadius K R δ)^2 := by
  let r := massRadius K R δ
  let A := max 1 (max (max (m r) (2*(m r)^2)) (referenceCost K R (m r)))
  let F := 4*K*(|Flow.pointCap 2 K R|+1)+1
  have hK := sp.one
  have hF : 0 < F := by unfold F; positivity
  have hr : 0 < r := lt_min zero_lt_one (div_pos (by positivity) hF)
  have hr' : r ≤ 1 := min_le_left _ _
  have h₁ : F*r ≤ δ^2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hF).mp (min_le_right _ _)
  obtain ⟨z,hz⟩ := app r hr
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hh : max (m r) (2*(m r)^2) ≤ A ∧ referenceCost K R (m r) ≤ A :=
    max_le_iff.mp (le_max_right _ _)
  have h := Real.sqrt_le_sqrt (show s ≤ (r^2/A)^2 from ht.trans (min_le_right _ _))
  rw [Real.sqrt_sq (by positivity),le_div_iff₀ hA,mul_comm] at h
  have hm := (mul_le_mul_of_nonneg_right hh.2 (Real.sqrt_nonneg _)).trans h
  have hp : s ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by
    rw [sq]; exact mul_le_of_le_one_right hs.le (ht.trans (min_le_left _ _)))
  refine ⟨hz.weighted sp hs.le hr hr' hδ ((mul_le_mul hh.1 hp hs.le hA.le).trans h) h₁
    (hz.initial_mass sp f init hs.le hr hm) (sp.reference f init hs).1.image,?_⟩
  have he := hz.initial_energy sp f init hs.le hm
  change _ ≤ r^2
  linarith only [he,sq_nonneg ‖u s-z‖]

end CNSAV.Paper
