import CNSAV.EndpointStages

/-! The scalar elimination outputs used both on the first two steps and with later CN averages. -/

namespace CNSAV
variable {c d γ β g z s a : ℝ}

/-- The three algebraic branches of the scalar computation at a fixed
old value s and two response pairings a and g. Each gives the new
stage z and its two velocity coefficients. -/
def Coefficients (c d γ β s a g z : ℝ) :=
  let ρ := c*β
  let σ := d*β
  let D := 1+d*γ
  let w := (s/σ+a)/(D/ρ/σ+g)
  0 < D+ρ*σ*g ∧ z=(s+σ*a)/(D+ρ*σ*g) ∧
  (g=0 → z=(s+σ*a)/D) ∧ 0 < D/ρ/σ+g ∧ w/ρ=z ∧ w=ρ*z ∧ w/c=β*z

/-- A positive exponential factor makes the divided equations
legitimate. The unscaled Schur formula implies all three branches. -/
theorem coefficients (hc : 0 < c) (hd : 0 < d) (hγ : 0 ≤ γ) (hb : 0 < β)
    (hg : 0 ≤ g) (hz : z=(s+d*β*a)/(1+d*γ+c*d*β^2*g)) :
    Coefficients c d γ β s a g z := by
  rw [show c*d*β^2=c*β*(d*β) by ring] at hz
  rw [hz]
  obtain ⟨hp,h₁,h₂,h₃,h₄⟩ := scaled_schur hc hd hb hγ hg s a
  exact ⟨by positivity,rfl,h₄,hp,h₁,h₂,h₃⟩

end CNSAV
