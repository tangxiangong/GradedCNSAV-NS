import CNSAV.Discrete
import CNSAV.GalerkinSteps

/-! The Oseen prediction is used only on the initial interval. The same
exponential SAV step is solved on both sides of its last node. Step n
advances the endpoint sequences from index n to index n+1. -/
namespace CNSAV
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Two backward Euler starts followed by the ratio of the right node to the
sum of the two nodes. -/
noncomputable def weightedTheta (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < 2 then 1 else t (n+1)/(t (n+1)+t n)

/-- On nonnegative increasing nodes the energy coefficient is nonnegative. -/
theorem weightedTheta_jump_nonneg {t : ℕ → ℝ} {n : ℕ}
    (hprev : 0 ≤ t n) (hinc : t n < t (n+1)) :
    0 ≤ 2*weightedTheta t n-1 := by
  unfold weightedTheta
  split
  · norm_num
  · have hsum : 0 < t (n+1)+t n := by linarith
    rw [sub_nonneg, ← mul_div_assoc, le_div_iff₀ hsum]
    linarith

/-- At each weighted step the numerical dissipation coefficient equals the
step length divided by the sum of the two nodes. -/
theorem weightedTheta_jump_regular {t : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hprev : 0 ≤ t n) (hinc : t n < t (n+1)) :
    2*weightedTheta t n-1 = (t (n+1)-t n)/(t (n+1)+t n) := by
  have hsum : 0 < t (n+1)+t n := by linarith
  rw [weightedTheta,if_neg (not_lt.mpr hn)]
  field_simp
  ring

variable [CompleteSpace H] [CompleteSpace V]

/-- The shared velocity matrix on the discrete solenoidal space. The parameter
`c` is the step length times the stage weight. -/
noncomputable def stokesShift (J : H ≃L[ℝ] V) (ν c : ℝ) : V →ₗ[ℝ] V :=
  LinearMap.id + (c*ν) • (stokesOperator J).toLinearMap

/-- Testing the shifted Stokes equation with its solution gives coercivity
in the mass norm, independent of any spatial inverse estimate. -/
theorem stokesShift_coercive (J : H ≃L[ℝ] V) {c ν : ℝ} (hc : 0 ≤ c) (hν : 0 ≤ ν)
    (v : V) : ‖v‖^2 ≤ ⟪stokesShift J ν c v,v⟫ := by
  change ‖v‖^2 ≤ ⟪v+(c*ν) • stokesOperator J v,v⟫
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,stokesOperator_energy]
  exact le_add_of_nonneg_right (by positivity)

/-- Coercivity ensures that the shared Stokes equations have at most one solution. -/
theorem stokesShift_injective (J : H ≃L[ℝ] V) {c ν : ℝ} (hc : 0 ≤ c) (hν : 0 ≤ ν) :
    Function.Injective (stokesShift J ν c) :=
  LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun v hv => by
      have h := stokesShift_coercive J hc hν v
      rw [hv,inner_zero_left] at h
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg v])))

/-- The Stokes matrix admits a unique response to every velocity load in
finite dimensions. -/
theorem stokesShift_bijective [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V) {c ν : ℝ}
    (hc : 0 ≤ c) (hν : 0 ≤ ν) : Function.Bijective (stokesShift J ν c) := by
  have inj := stokesShift_injective J hc hν
  exact ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩

/-- The second Stokes response contributes a nonnegative Schur denominator
term bounded by the squared mass norm of its load. -/
theorem stokesShift_response_pairing (J : H ≃L[ℝ] V) {c ν : ℝ} {d G : V}
    (hc : 0 ≤ c) (hν : 0 ≤ ν) (hd : stokesShift J ν c d = G) :
    0 ≤ ⟪G,d⟫ ∧ ⟪G,d⟫ ≤ ‖G‖^2 := by
  have stiff := stokesShift_coercive J hc hν d
  rw [hd] at stiff
  have cauchy := real_inner_le_norm G d
  have dnorm : ‖d‖ ≤ ‖G‖ := by
    by_cases h : d = 0
    · simp [h]
    · exact le_of_mul_le_mul_right (by nlinarith only [stiff,cauchy]) (norm_pos_iff.mpr h)
  exact ⟨(sq_nonneg _).trans stiff,cauchy.trans (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left dnorm (norm_nonneg _))⟩

/-- A dual load bound controls the Schur term in the energy norm without a
spatial inverse inequality. The factor `c*ν` comes from the shifted stiffness. -/
theorem stokesShift_dual_pairing (J : H ≃L[ℝ] V) {c ν F : ℝ} {d G : V}
    (hc : 0 ≤ c) (hν : 0 ≤ ν) (hF : 0 ≤ F) (hd : stokesShift J ν c d = G)
    (load : ∀ v, ⟪G,v⟫ ≤ F*‖J.symm v‖) :
    (c*ν)*⟪G,d⟫ ≤ F^2 := by
  have h := congrArg (fun v : V => ⟪v,d⟫) hd
  change ⟪d+(c*ν) • stokesOperator J d,d⟫ = ⟪G,d⟫ at h
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    stokesOperator_energy] at h
  have hload := load d
  by_cases hz : ‖J.symm d‖ = 0
  · rw [hz,mul_zero] at hload
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc hν) hload).trans (sq_nonneg _)
  · have hpos := lt_of_le_of_ne (norm_nonneg (J.symm d)) (Ne.symm hz)
    have hsmall : (c*ν)*‖J.symm d‖ ≤ F :=
      le_of_mul_le_mul_right (by nlinarith only [h,hload,sq_nonneg ‖d‖]) hpos
    calc
      _ ≤ (c*ν)*(F*‖J.symm d‖) := mul_le_mul_of_nonneg_left hload (mul_nonneg hc hν)
      _ = F*((c*ν)*‖J.symm d‖) := by ring
      _ ≤ F*F := mul_le_mul_of_nonneg_left hsmall hF
      _ = _ := (pow_two F).symm

/-- For the Stokes response to the previous velocity the squared energy norm times the shift is
bounded by one quarter of the squared mass norm of that datum. -/
theorem stokesShift_filter_bound (J : H ≃L[ℝ] V) {c ν : ℝ} {a old : V}
    (ha : stokesShift J ν c a = old) :
    c*ν*‖J.symm a‖^2 ≤ ‖old‖^2/4 := by
  have h := congrArg (fun x : V => ⟪x,a⟫) ha
  change ⟪a+(c*ν) • stokesOperator J a,a⟫ = ⟪old,a⟫ at h
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,stokesOperator_energy] at h
  nlinarith only [h,real_inner_le_norm old a,sq_nonneg (‖a‖-‖old‖/2)]

/-- The shared shifted Stokes form is symmetric in the mass inner product. -/
theorem stokesShift_symmetric (J : H ≃L[ℝ] V) (ν c : ℝ) (u v : V) :
    ⟪stokesShift J ν c u,v⟫ = ⟪u,stokesShift J ν c v⟫ := by
  change ⟪u+(c*ν) • stokesOperator J u,v⟫ = ⟪u,v+(c*ν) • stokesOperator J v⟫
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    stokesOperator_symmetric J u v]

/-- The last Oseen step ends at node cut. Thereafter both weights are 1/2. -/
noncomputable def velocityWeight (cut : ℕ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < cut then weightedTheta t n else 1/2

/-- Both weights are in the stability interval independently of the mesh. -/
theorem weights_bounds (cut : ℕ) {t : ℕ → ℝ} {n : ℕ}
    (hs : 0 ≤ t n) (hst : t n < t (n+1)) :
    (1/2 ≤ velocityWeight cut t n ∧ velocityWeight cut t n ≤ 1) ∧
    (1/2 ≤ savWeight n ∧ savWeight n ≤ 1) := by
  constructor
  · unfold velocityWeight
    split
    · refine ⟨by linarith [weightedTheta_jump_nonneg hs hst],?_⟩
      unfold weightedTheta
      split
      · exact le_rfl
      · rw [div_le_iff₀ (by linarith : 0 < t (n+1)+t n)]
        linarith
    · norm_num
  · unfold savWeight
    split <;> norm_num

/-- The skew part of the Oseen operator has zero quadratic form. -/
theorem unique_predictor [FiniteDimensional ℝ V] (J : H ≃L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] V) (skew : ∀ y v, ⟪B y v,v⟫=0)
    {ν c : ℝ} (hc : 0 ≤ c) (hν : 0 ≤ ν) (old Y : V) :
    ∃! P, stokesShift J ν c P + c • B Y P = old := by
  let L := stokesShift J ν c + c • (B Y).toLinearMap
  have coe : ∀ v, ‖v‖^2 ≤ ⟪L v,v⟫ := by
    intro v
    change _ ≤ ⟪stokesShift J ν c v+c • B Y v,v⟫
    rw [inner_add_left,real_inner_smul_left,skew,mul_zero,add_zero]
    exact stokesShift_coercive J hc hν v
  obtain ⟨inj,surj⟩ := bijective_of_coercive L coe
  obtain ⟨P,hP⟩ := surj old
  exact ⟨P,hP,fun _ h => inj (h.trans hP.symm)⟩

/-- The Oseen prediction and a single shifted Stokes solve give the
orthogonal decomposition of the first Stokes response and bound the
feedback. The bound uses only the old mass, even on the first step. -/
theorem oseen_response (J : H ≃L[ℝ] V) {c ν : ℝ} {old G P w : V}
    (hc : 0 ≤ c) (hν : 0 ≤ ν) (hp : stokesShift J ν c P+c • G=old)
    (hw : stokesShift J ν c w=G) (hg : ⟪G,P⟫=0) :
    stokesShift J ν c (P+c • w)=old ∧
    0 ≤ ⟪G,w⟫ ∧ c^2*⟪G,w⟫ ≤ ‖old‖^2 := by
  let a := P+c • w
  have ha : stokesShift J ν c a=old := by rw [show a=P+c • w by rfl,map_add,map_smul,hw,hp]
  refine ⟨ha,(stokesShift_response_pairing J hc hν hw).1,?_⟩
  have hpa := stokesShift_symmetric J ν c P w
  rw [hw,real_inner_comm G P,hg] at hpa
  have hid : ⟪old,a⟫=⟪stokesShift J ν c P,P⟫+c^2*⟪G,w⟫ := by
    unfold a
    rw [← hp,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,hg,hpa]
    ring
  have h₁ := stokesShift_coercive J hc hν P
  have h₂ := (stokesShift_response_pairing J hc hν ha).2
  linarith only [h₁,h₂,hid,sq_nonneg ‖P‖]

omit [CompleteSpace V] in
/-- The exact Oseen formula for Q, its convection work, and the
semi-implicit transport identity. No division by the scalar occurs. -/
theorem oseen_stage (L : V →ₗ[ℝ] V) (B : V →L[ℝ] V)
    {P old w Q : V} {c β q : ℝ}
    (inj : Function.Injective L) (hp : L P+c • B P=old)
    (hw : L w=B P) (hg : ⟪B P,P⟫=0) (hm : L Q+(c*β*q) • B P=old) :
    Q=P+(c*(1-β*q)) • w ∧
    ⟪B P,Q⟫ = -c*⟪B P,w⟫*(β*q-1) ∧
    (β*q) • B P=B Q+(β*q-1) • B (P+c • w) := by
  have he : Q=P+(c*(1-β*q)) • w := by
    apply inj
    rw [map_add,map_smul,hw,eq_sub_of_add_eq hm,← hp]
    module
  refine ⟨he,?_,?_⟩
  · rw [he,inner_add_right,real_inner_smul_right,hg]
    ring
  · rw [he,map_add,map_smul,map_add,map_smul]
    module

/-- The time-dependent convective load after computing the predictor. -/
noncomputable def convectionLoad (B : V →L[ℝ] V →L[ℝ] V)
    (t : ℕ → ℝ) (U P : ℕ → V) (n : ℕ) : V := B (history t U n) (P n)

/-- The fully discrete equations on all intervals, with predictor P n on
interval [t n,t (n+1)]. Only the starting datum and the equations are
imposed on the unknown velocity and scalar sequences. -/
structure WeightedTrajectory (N cut : ℕ) (t : ℕ → ℝ) (ν γ : ℝ) (u₀ : V)
    (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V) (U P : ℕ → V) (S : ℕ → ℝ) : Prop where
  /-- The starting steps belong to the initial interval. -/
  starts : 2 ≤ cut
  /-- Last predicted node belongs to the partition. -/
  last : cut ≤ N
  /-- Origin of the time grid. -/
  origin : t 0=0
  /-- Each step is positive. -/
  inc : ∀ n < N, t n < t (n+1)
  /-- The finite element mass projection of the initial velocity. -/
  initial : U 0=u₀
  /-- The scalar starts at one. -/
  scalarInitial : S 0=1
  /-- Energy cancellation of the given bilinear form. -/
  skew : ∀ y v, ⟪B y v,v⟫=0
  /-- Prediction on the first cut intervals. -/
  oseen : ∀ n < cut,
    let c := velocityWeight cut t n*(t (n+1)-t n)
    stokesShift J ν c (P n)+c • convectionLoad B t U P n=U n
  /-- Both factors are extrapolated after the last predicted step. -/
  extrapolate : ∀ n, cut ≤ n → n < N → P n=history t U n
  /-- The same SAV equations on both parts of the partition. -/
  advance : ∀ n < N, Step (velocityWeight cut t n) (savWeight n) (t (n+1)-t n)
    ν γ (beta γ t n) (stokesOperator J).toLinearMap
    (convectionLoad B t U P n) (U (n+1)) (U n) (S (n+1)) (S n)

namespace WeightedTrajectory
variable {N cut : ℕ} {t : ℕ → ℝ} {ν γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P : ℕ → V} {S : ℕ → ℝ}
    (h : WeightedTrajectory N cut t ν γ u₀ J B U P S)
include h

/-- Nonnegative nodes follow from the origin and successive increments. -/
theorem time_nonneg {i : ℕ} (hi : i ≤ N) : 0 ≤ t i := by
  induction i with
  | zero => exact h.origin.ge
  | succ i ih => exact (ih (by omega)).trans (h.inc i (by omega)).le

/-- The energy of the actual velocity and scalar is bounded at every node. -/
theorem stable (hν : 0 ≤ ν) (hγ : 0 ≤ γ) {i : ℕ} (hi : i ≤ N) :
    ‖U i‖^2+(S i)^2 ≤ ‖u₀‖^2+1 := by
  induction i with
  | zero => simp [h.initial,h.scalarInitial]
  | succ i ih =>
    have hi' : i < N := hi
    have hstep := h.inc i hi'
    have hb := weights_bounds cut (h.time_nonneg hi'.le) hstep
    refine ((h.advance i hi').nonincrease hb.1.1 hb.2.1 (sub_nonneg.mpr hstep.le)
      hν hγ ?_).trans (ih hi'.le)
    intro v
    change 0 ≤ ⟪stokesOperator J v,v⟫
    rw [stokesOperator_energy]
    exact sq_nonneg _

/-- The Oseen work identity holds for the actual scalar and velocity
stages. A single nonnegative number D controls both equations. -/
theorem initial_work [FiniteDimensional ℝ V] (hν : 0 ≤ ν) {n : ℕ} (hn : n < cut) :
    let θ := velocityWeight cut t n
    let c := θ*(t (n+1)-t n)
    let Y := history t U n
    let G := convectionLoad B t U P n
    let Q := stage θ (U (n+1)) (U n)
    let z := beta γ t n * scalarStage (savWeight n) (S (n+1)) (S n)
    ∃ w : V, stokesShift J ν c w=G ∧ 0 ≤ ⟪G,w⟫ ∧ c^2*⟪G,w⟫ ≤ ‖U n‖^2 ∧
      ⟪G,Q⟫ = -c*⟪G,w⟫*(z-1) ∧ z • G=B Y Q+(z-1) • B Y (P n+c • w) := by
  have hn' := lt_of_lt_of_le hn h.last
  have hinc := h.inc n hn'
  have hb := weights_bounds cut (h.time_nonneg hn'.le) hinc
  have hθ : 0 < velocityWeight cut t n := by linarith [hb.1.1]
  have hϑ : 0 < savWeight n := by linarith [hb.2.1]
  have hc := mul_nonneg hθ.le (sub_nonneg.mpr hinc.le)
  obtain ⟨inj,surj⟩ := stokesShift_bijective J hc hν
  obtain ⟨w,hw⟩ := surj (convectionLoad B t U P n)
  have hp := h.oseen n hn
  have hg := h.skew (history t U n) (P n)
  have hr := oseen_response J hc hν hp hw hg
  have hm := ((step_iff_stage hθ hϑ).mp (h.advance n hn')).1
  have he := oseen_stage _ (B (history t U n)) inj hp hw hg hm
  exact ⟨w,hw,hr.2.1,hr.2.2,he.2⟩

end WeightedTrajectory
end CNSAV
