import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original exponential scalar is advanced at every step. The two
quadrature weights can differ in the initial interval. The positive
operator A in this file represents minus the paper's A_h. -/
namespace CNSAV
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Endpoint average in the velocity space. -/
noncomputable def stage (θ : ℝ) (u old : V) : V := θ • u + (1-θ) • old

/-- Linear average of the new scalar and the previous scalar. -/
noncomputable def scalarStage (ϑ s prev : ℝ) : ℝ := ϑ*s+(1-ϑ)*prev

/-- The extrapolated velocity at the beginning of step n+1. -/
noncomputable def history (t : ℕ → ℝ) (U : ℕ → V) (n : ℕ) : V :=
  if n < 2 then U n else
    let r := (t (n+1)-t n)/(t n-t (n-1))
    (1+r/2) • U n - (r/2) • U (n-1)

/-- Backward Euler for the first two scalar steps, then Crank–Nicolson. -/
noncomputable def savWeight (n : ℕ) : ℝ := if n < 2 then 1 else 1/2

/-- The prescribed exponential SAV, with unit initial value. -/
noncomputable def exactSAV (γ t : ℝ) : ℝ := Real.exp (-γ*t)

/-- Reciprocal of the exact scalar at the evaluation time. -/
noncomputable def beta (γ : ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.exp (γ*(if n < 2 then t (n+1) else (t (n+1)+t n)/2))

/-- A discrete SAV step. G is the known convective load in both equations.
The velocity, new scalar and old scalar are genuine endpoint values. -/
structure Step (θ ϑ k ν γ β : ℝ) (A : V →ₗ[ℝ] V) (G u old : V) (s prev : ℝ) : Prop where
  /-- The velocity equation multiplied by k. -/
  momentum : u-old+(k*ν) • A (stage θ u old) +
    (k*β*scalarStage ϑ s prev) • G = 0
  /-- The exponential SAV recurrence multiplied by k. -/
  scalar : s-prev+k*γ*scalarStage ϑ s prev = k*β*⟪G,stage θ u old⟫

/-- Polarization with an arbitrary right-endpoint weight. -/
theorem polarization (θ : ℝ) (u old : V) :
    2*⟪u-old, stage θ u old⟫ =
      ‖u‖^2-‖old‖^2+(2*θ-1)*‖u-old‖^2 := by
  simp only [stage, inner_add_right, real_inner_smul_right, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_sub_sq_real,real_inner_comm old u]
  ring

variable {θ ϑ k ν γ β : ℝ} {A : V →ₗ[ℝ] V} {G u old : V} {s prev : ℝ}

/-- Test the actual projected momentum equation by an arbitrary velocity. -/
theorem Step.test (h : Step θ ϑ k ν γ β A G u old s prev) (v : V) :
    ⟪u-old,v⟫+k*ν*⟪A (stage θ u old),v⟫+
    k*β*scalarStage ϑ s prev*⟪G,v⟫ = 0 := by
  simpa only [inner_add_left,real_inner_smul_left,inner_zero_left] using
    congrArg (fun x : V => ⟪x,v⟫) h.momentum

/-- Equal and opposite convection work in the two tests gives the joint
kinetic and SAV energy identity, including both jump terms. -/
theorem Step.energy (h : Step θ ϑ k ν γ β A G u old s prev) :
    let Q := stage θ u old
    let q := scalarStage ϑ s prev
    ‖u‖^2+s^2-(‖old‖^2+prev^2)+(2*θ-1)*‖u-old‖^2+(2*ϑ-1)*(s-prev)^2
      +2*k*(ν*⟪A Q,Q⟫+γ*q^2) = 0 := by
  have hs : 2*(s-prev)*scalarStage ϑ s prev =
      s^2-prev^2+(2*ϑ-1)*(s-prev)^2 := by unfold scalarStage; ring
  dsimp only
  linear_combination 2*h.test (stage θ u old) + 2*scalarStage ϑ s prev*h.scalar -
    polarization θ u old - hs

/-- Unconditional joint stability. No order condition on the ratio of time
steps or relation to a spatial scale enters this estimate. -/
theorem Step.nonincrease (h : Step θ ϑ k ν γ β A G u old s prev)
    (hθ : 1/2 ≤ θ) (hϑ : 1/2 ≤ ϑ) (hk : 0 ≤ k) (hν : 0 ≤ ν) (hγ : 0 ≤ γ)
    (positive : ∀ v, 0 ≤ ⟪A v,v⟫) : ‖u‖^2+s^2 ≤ ‖old‖^2+prev^2 := by
  have en := h.energy
  dsimp only at en
  have hu := mul_nonneg (by linarith : 0 ≤ 2*θ-1) (sq_nonneg ‖u-old‖)
  have hs := mul_nonneg (by linarith : 0 ≤ 2*ϑ-1) (sq_nonneg (s-prev))
  have hd := mul_nonneg (by positivity : 0 ≤ 2*k) (add_nonneg
    (mul_nonneg hν (positive (stage θ u old))) (mul_nonneg hγ (sq_nonneg (scalarStage ϑ s prev))))
  linarith only [en,hu,hs,hd]

/-- The Stokes operator shifted by the velocity time step. -/
noncomputable def shift (A : V →ₗ[ℝ] V) (c ν : ℝ) : V →ₗ[ℝ] V :=
  LinearMap.id + (c*ν) • A

/-- Equivalent equations for the two stage variables. -/
def StageEquations (L : V →ₗ[ℝ] V) (c d γ β : ℝ) (old G : V) (prev : ℝ) (x : V × ℝ) : Prop :=
  L x.1+(c*β*x.2) • G=old ∧ x.2-prev+d*γ*x.2=d*β*⟪G,x.1⟫

/-- Convert between endpoint and stage equations by multiplying with the
respective weights. In particular no division by the computed scalar occurs. -/
theorem step_iff_stage (hθ : 0 < θ) (hϑ : 0 < ϑ) :
    Step θ ϑ k ν γ β A G u old s prev ↔
    StageEquations (shift A (θ*k) ν) (θ*k) (ϑ*k) γ β old G prev
      (stage θ u old,scalarStage ϑ s prev) := by
  let Q := stage θ u old
  let q := scalarStage ϑ s prev
  have qid : q-prev = ϑ*(s-prev) := by unfold q scalarStage; ring
  have vid : shift A (θ*k) ν Q+(θ*k*β*q) • G-old =
      θ • (u-old+(k*ν) • A Q+(k*β*q) • G) := by
    change Q+(θ*k*ν) • A Q+(θ*k*β*q) • G-old=_
    unfold Q stage
    module
  unfold StageEquations
  change _ ↔ shift A (θ*k) ν Q+(θ*k*β*q) • G=old ∧
    q-prev+ϑ*k*γ*q=ϑ*k*β*⟪G,Q⟫
  rw [← sub_eq_zero,vid,smul_eq_zero,or_iff_right hθ.ne',qid]
  constructor
  · intro h
    refine ⟨h.momentum,?_⟩
    have he := h.scalar
    change s-prev+k*γ*q=k*β*⟪G,Q⟫ at he
    linear_combination ϑ*he
  · rintro ⟨hu,hs⟩
    refine ⟨hu,?_⟩
    change s-prev+k*γ*q=k*β*⟪G,Q⟫
    apply mul_left_cancel₀ hϑ.ne'
    linear_combination hs

/-- Invert a finite-dimensional real linear map by testing its homogeneous
equation; this applies to the Oseen matrix as well as the Stokes matrix. -/
theorem bijective_of_coercive [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] V)
    (pos : ∀ v, ‖v‖^2 ≤ ⟪L v,v⟫) : Function.Bijective L := by
  have inj := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
    (fun v hv => by
      have hp := pos v
      rw [hv,inner_zero_left] at hp
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])))
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

/-- Exact Schur complement for the distinct velocity and scalar weights. -/
theorem sav_elimination (L : V →ₗ[ℝ] V) (c d γ β prev : ℝ) (old G a w : V)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hγ : 0 ≤ γ)
    (positive : ∀ v, ‖v‖^2 ≤ ⟪L v,v⟫) (injective : Function.Injective L)
    (ha : L a=old) (hw : L w=G) (x : V × ℝ) :
    StageEquations L c d γ β old G prev x ↔
    x.2 = (prev+d*β*⟪G,a⟫)/(1+d*γ+c*d*β^2*⟪G,w⟫) ∧
    x.1 = a-(c*β*x.2) • w := by
  have hp := positive w
  rw [hw] at hp
  have hgw : 0 ≤ ⟪G,w⟫ := (sq_nonneg _).trans hp
  have den : 0 < 1+d*γ+c*d*β^2*⟪G,w⟫ := by positivity
  rw [eq_div_iff den.ne']
  constructor
  · rintro ⟨hm,hs⟩
    have hx : x.1 = a-(c*β*x.2) • w := by
      apply injective
      rw [map_sub,map_smul,ha,hw]
      exact eq_sub_of_add_eq hm
    rw [hx,inner_sub_right,real_inner_smul_right] at hs
    refine ⟨?_,hx⟩
    linear_combination hs
  · rintro ⟨hs,hx⟩
    refine ⟨?_,?_⟩
    · rw [hx,map_sub,map_smul,ha,hw,sub_add_cancel]
    · rw [hx,inner_sub_right,real_inner_smul_right]
      linear_combination hs

/-- Exactly one pair of velocity and scalar stages exists for each known
load G, with nonnegative viscosity and damping. -/
theorem unique_stage [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] V)
    (c d γ β prev : ℝ) (old G : V) (hc : 0 ≤ c) (hd : 0 ≤ d) (hγ : 0 ≤ γ)
    (pos : ∀ v, ‖v‖^2 ≤ ⟪L v,v⟫) :
    ∃! x, StageEquations L c d γ β old G prev x := by
  obtain ⟨inj,surj⟩ := bijective_of_coercive L pos
  obtain ⟨a,ha⟩ := surj old
  obtain ⟨w,hw⟩ := surj G
  let z := (prev+d*β*⟪G,a⟫)/(1+d*γ+c*d*β^2*⟪G,w⟫)
  let x := (a-(c*β*z) • w,z)
  let sch := sav_elimination L c d γ β prev old G a w hc hd hγ pos inj ha hw
  refine ⟨x,(sch x).2 ⟨rfl,rfl⟩,?_⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := (sch y).1 hy
  exact Prod.ext (h₂.trans (by rw [h₁])) h₁

end CNSAV
