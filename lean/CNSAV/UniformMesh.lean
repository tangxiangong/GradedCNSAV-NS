import CNSAV.TimeTheorem

/-! Time thresholds and constants are identical on two graded
partitions with the same physical parameters and comparison constants.
The partitions need not share intermediate nodes or their cardinality. -/

namespace CNSAV.Paper.Partition
variable {N M : ℕ} {t s : ℕ → ℝ} {τ σ α A T K R p d γ δ : ℝ}
    (r : Partition N t τ α A T) (q : Partition M s σ α A T)
include r q

/-- The proof switch time is fixed before choosing the number of steps. -/
theorem proofTime_eq (m : ℝ → ℝ) (K R p d γ : ℝ) :
    proofTime r.grading.grid d γ K R p (tolerance r.grading.grid) m =
    proofTime q.grading.grid d γ K R p (tolerance q.grading.grid) m := by
  simp only [proofTime,windowCost,comparisonCost,r.final,q.final]
  rfl

private theorem common_controls (K R δ : ℝ) {a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    controls r.grading.grid K R δ hp ha = controls q.grading.grid K R δ hp ha := by
  simp only [controls,analyticCap,frontCap,historyCap,r.final,q.final]
  rfl

private theorem common_limit (c : Controls) (γ R b : ℝ) :
    stepLimit r.grading.grid c γ R b = stepLimit q.grading.grid c γ R b := by
  simp only [stepLimit,restartThreshold,tailRate,restartRate,frontRate,frontStart,
    Startup.startupFactor,Startup.incrementFactor,frontCost,frontLoad,r.final,q.final]
  rfl

private theorem common_rates (c : Controls) (γ K R X Y : ℝ) :
    timeConstants r.grading.grid c γ K R X Y = timeConstants q.grading.grid c γ K R X Y := by
  simp only [timeConstants,gradientRate,clipRatio,gradientDataCost,perturbationCost,gradSourceCost,
    savConstant,timeConstant,tailRate,restartRate,frontRate,frontStart,Startup.startupFactor,
    Startup.incrementFactor,frontCost,frontLoad,r.final,q.final]
  rfl

private theorem common_closed (γ K R δ : ℝ) {a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    closedConstants r.grading.grid γ K R δ hp ha = closedConstants q.grading.grid γ K R δ hp ha := by
  dsimp only [closedConstants]
  rw [common_controls r q K R δ hp ha,common_rates r q]
  simp only [transportCost,gradientCap,priorCap,nodeCap,clippedFactor,r.final,q.final]
  rfl

/-- The same positive threshold and all seven constants work on every
mesh of the family. Evaluating the formulas on any one member suffices. -/
theorem timeChoice_eq (γ : ℝ) (m : ℝ → ℝ) (hK : 1 ≤ K) (hR : 0 ≤ R)
    (hp : 1 < p) (hd : 0 < d) :
    timeChoice r.grading.grid γ m hK hR hp hd = timeChoice q.grading.grid γ m hK hR hp hd := by
  have aux (b₁ b₂ : ℝ) (eq : b₁=b₂) (h₁ : 0 < b₁/2) (h₂ : 0 < b₂/2) (δ : ℝ) :
      stepLimit r.grading.grid (controls r.grading.grid K R δ hp h₁) γ R b₁ =
        stepLimit q.grading.grid (controls q.grading.grid K R δ hp h₂) γ R b₂ ∧
      closedConstants r.grading.grid γ K R δ hp h₁ =
        closedConstants q.grading.grid γ K R δ hp h₂ := by
    subst b₂
    rw [common_controls r q K R δ hp h₁,common_limit r q]
    exact ⟨rfl,common_closed r q γ K R δ hp h₁⟩
  have h₁ := (choose_window r.grading.grid m hK hR hp r.grading.grid.tolerance_spec.2.1 hd γ).1
  have h₂ := (choose_window q.grading.grid m hK hR hp q.grading.grid.tolerance_spec.2.1 hd γ).1
  have eq := aux _ _ (proofTime_eq r q m K R p d γ) (half_pos h₁) (half_pos h₂)
    (localLimit r.grading.grid K R p (tolerance r.grading.grid))
  exact (show ∀ x y : TimeChoice, x.step=y.step ∧ x.rates=y.rates → x=y by
    rintro ⟨a,h,b⟩ ⟨a',h',b'⟩
    simp only [TimeChoice.mk.injEq]
    exact id) _ _ eq

end CNSAV.Paper.Partition
