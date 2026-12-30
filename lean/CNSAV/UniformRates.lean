import CNSAV.LocalRates
import CNSAV.AnalyticAssembly

/-! Eliminate the projected initial norm from the constants and step
restrictions of the time theorem. The argument uses monotonicity, with
the scalar square root of the common mass budget as the comparison datum. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}
open LocalAbsorption

variable {g : Grid N t τ α} {c : Controls}

/-- Comparisons needed in order to replace the norm of a projected datum
by a scalar independent of the spatial mesh. -/
structure RateBounds (g : Grid N t τ α) (c : Controls) (γ R : ℝ) (u₀ : V) : Prop where
  /-- The threshold decreases with the permitted initial mass. -/
  threshold : restartThreshold g c γ (Real.sqrt R) ≤ restartThreshold g c γ u₀
  /-- Uniform upper bound on the combined energy multiplier. -/
  time : timeConstant g c γ u₀ ≤ timeConstant g c γ (Real.sqrt R)
  /-- Uniform upper bound on the exponential SAV estimate. -/
  sav : savConstant g c γ u₀ ≤ savConstant g c γ (Real.sqrt R)
  /-- Uniformity for the nodal gradient test. -/
  gradient : ∀ X Y, 0 ≤ X → 0 ≤ Y →
    gradientRate g c γ u₀ X Y ≤ gradientRate g c γ (Real.sqrt R) X Y

omit [CompleteSpace V] [InnerProductSpace ℝ V] in
private theorem front_mono (g : Grid N t τ α) (c : Controls) (γ R : ℝ)
    (init : ‖u₀‖^2 ≤ R) :
    scalarConstant g γ u₀ ≤ scalarConstant g γ (Real.sqrt R) ∧
    frontRate g c γ u₀ ≤ frontRate g c γ (Real.sqrt R) := by
  have hR := (sq_nonneg _).trans init
  have hc := zero_le_one.trans c.one
  have hn := zero_le_one.trans (negativeWeight_one g)
  have hμ : 0 < 4*α-3 := by linarith [g.alphaLower]
  have hs : scalarConstant g γ u₀ ≤ scalarConstant g γ (Real.sqrt R) := by
    unfold scalarConstant SAV.cap
    rw [Real.norm_eq_abs,sq_abs,Real.sq_sqrt hR]
    gcongr
  have h₀ := scalarConstant_nonneg g γ u₀
  have h₁ := scalarConstant_nonneg g γ (Real.sqrt R)
  have hd : 0 ≤ dualCost (negativeWeight g) ((4*α-3)/12) := by unfold dualCost; positivity
  refine ⟨hs,?_⟩
  unfold frontRate frontStart Startup.startupFactor Startup.incrementFactor frontCost frontLoad
  gcongr

omit [CompleteSpace V] [InnerProductSpace ℝ V] in
private theorem threshold_mono (g : Grid N t τ α) (c : Controls)
    (h : restartRate g c γ u₀+tailRate g c γ u₀ ≤
      restartRate g c γ (Real.sqrt R)+tailRate g c γ (Real.sqrt R)) :
    restartThreshold g c γ (Real.sqrt R) ≤ restartThreshold g c γ u₀ := by
  have hc := zero_le_one.trans c.one
  have hp := zero_lt_one.trans c.exponent
  have he : 0 < 1-1/c.p := sub_pos.mpr ((div_lt_one hp).mpr c.exponent)
  unfold restartThreshold Continuation.threshold Continuation.interpolationFactor
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

/-- Monotonicity of all time bounds used in the final theorem. -/
theorem uniform_rates (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (g : Grid N t τ α) (c : Controls) : RateBounds g c γ R u₀ := by
  obtain ⟨hs,hf⟩ := front_mono g c γ R init
  have hμ : 0 < 4*α-3 := by linarith [g.alphaLower]
  have ht := sol.time_nonneg (le_refl (N+2))
  have h₀ := scalarConstant_nonneg g γ u₀
  have h₁ := scalarConstant_nonneg g γ (Real.sqrt R)
  have hn := zero_le_one.trans (negativeWeight_one g)
  have ha := c.separated
  have hr := zero_le_one.trans g.stepRatio_pos
  have hrestart : restartRate g c γ u₀ ≤ restartRate g c γ (Real.sqrt R) := by
    unfold restartRate
    gcongr
  have htail : tailRate g c γ u₀ ≤ tailRate g c γ (Real.sqrt R) := by
    unfold tailRate
    gcongr
  have htime : timeConstant g c γ u₀ ≤ timeConstant g c γ (Real.sqrt R) := by
    unfold timeConstant
    gcongr
  have hsav : savConstant g c γ u₀ ≤ savConstant g c γ (Real.sqrt R) := by
    unfold savConstant
    gcongr
  refine ⟨threshold_mono g c (add_le_add hrestart htail),htime,hsav,?_⟩
  intro X Y hX hY
  have he := timeConstant_nonneg sol g c
  have he' := he.trans htime
  have hsc : 0 ≤ savConstant g c γ u₀ := by unfold savConstant; positivity
  have hsc' := hsc.trans hsav
  unfold gradientRate gradientDataCost gradLoadCost perturbationCost gradSourceCost
  gcongr

end CNSAV.Paper
