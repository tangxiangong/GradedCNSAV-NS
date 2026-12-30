import CNSAV.AssembledForms

/-! The two linear responses and scalar elimination entirely in assembled coordinates. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter Paper
open scoped ContDiff RealInnerProductSpace Topology ENNReal

variable {Ω : Polygon} {A : ℝ} {e : Element} {l : Level Ω A e}

namespace Assembly
variable (a : Assembly l) {q : StreamSpace l} {i j n N : ℕ} {t : ℕ → ℝ}
    {x y z : l.space.mass} {u f : Velocity Ω} {p : Scalar Ω}
    {T d k c θ γ β : ℝ} {U Y : ℕ → l.space.mass} {S : ℕ → ℝ}

/-- Assembled response equations for a given computed scalar stream.
The operator shift is θk, d is the scalar weight times k, and z
is the new scalar stage. -/
structure Responses (a : Assembly l) (q : StreamSpace l) (θ k d γ β : ℝ)
    (u v y : l.space.mass) (s z : ℝ) (layer : Prop)
    (a₀ w : l.space.mass) (p b : Scalar Ω) : Prop where
  /-- Unit convection response. -/
  second : a.Tested (θ*k) w w (fun v => -a.load q y v) b
  /-- Oseen endpoint and the reconstructed first response, with pressure. -/
  early : layer → ∃ y₀ r, stage θ y₀ u=y ∧
    a.Tested k (y₀-u) y (fun v => k*a.load q y v) r ∧ a₀=y₀+k • w ∧ p=r+k • b
  /-- Separate first Stokes solve on the remaining steps. -/
  late : ¬layer → a.Tested k (a₀-u) (stage θ a₀ u) (fun _ => 0) p
  /-- Scalar elimination evaluated on the two assembled responses. -/
  scalar : z=(s+d*β*a.load q y (trialTest l (stage θ a₀ u)))/
    (1+d*γ+(θ*k)*d*β^2*a.load q y (trialTest l w))
  /-- Full endpoint update. -/
  update : v=a₀-(k*(β*z)) • w

/-- The discrete matrix equations are equivalent to the tested
mixed equations when the stream is obtained from its stiffness
solve. This includes both directions of the scalar formula. -/
theorem responses_iff (h : a.Stream x q) (θ k d γ β : ℝ)
    (u v y : l.space.mass) (s z : ℝ) (layer : Prop)
    (a₀ w : l.space.mass) (p b : Scalar Ω) :
    a.Responses q θ k d γ β u v y s z layer a₀ w p b ↔
      l.space.pair.EndpointSolve θ k d γ β u v y (l.transport q y) s z layer a₀ w p b := by
  have hn (r : l.space.pair.vel) : -a.load q y r=⟪-l.transport q y,(r : Velocity Ω)⟫ := by
    rw [inner_neg_left,a.load_eq h]
  have hk (r : l.space.pair.vel) : k*a.load q y r=⟪k • l.transport q y,(r : Velocity Ω)⟫ := by
    rw [real_inner_smul_left,a.load_eq h]
  have hz (r : l.space.pair.vel) : 0=⟪(0 : Velocity Ω),(r : Velocity Ω)⟫ :=
    (inner_zero_left _).symm
  have hs (r : l.space.mass) :
      a.load q y (trialTest l r)=⟪l.transport q y,l.space.mass.subtypeₗᵢ r⟫ :=
    a.load_eq h _ _
  constructor
  · intro g
    refine ⟨(a.tested_iff hn _ _ _ _).mp g.second,?_,
      fun hl => (a.tested_iff hz _ _ _ _).mp (g.late hl),?_,g.update⟩
    · intro hl
      obtain ⟨y₀,r,h₁,h₂,h₃,h₄⟩ := g.early hl
      exact ⟨y₀,r,h₁,(a.tested_iff hk _ _ _ _).mp h₂,h₃,h₄⟩
    · rw [← hs,← hs]
      exact g.scalar
  · intro g
    refine ⟨(a.tested_iff hn _ _ _ _).mpr g.second,?_,
      fun hl => (a.tested_iff hz _ _ _ _).mpr (g.late hl),?_,g.update⟩
    · intro hl
      obtain ⟨y₀,r,h₁,h₂,h₃,h₄⟩ := g.early hl
      exact ⟨y₀,r,h₁,(a.tested_iff hk _ _ _ _).mpr h₂,h₃,h₄⟩
    · rw [hs,hs]
      exact g.scalar

end Assembly

end CNSAV.Experiment
