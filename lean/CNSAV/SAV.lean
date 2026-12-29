import CNSAV.TimeWeightedStep

/-! Scalar consistency of the prescribed exponential, dissipative
feedback from the Oseen prediction, and the error at positive nodes.
Here the scalar defect is multiplied by the step length. -/
namespace CNSAV.SAV
open scoped RealInnerProductSpace

/-- The two normalized consistency defects at the midpoint. -/
theorem midpoint_exp {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    |(Real.exp (-x/2)+Real.exp (x/2))/2-1| ≤ x^2 ∧
    |1-Real.exp x+x*((1+Real.exp x)/2)| ≤ 2*x^3 := by
  have hu := Real.abs_exp_sub_one_sub_id_le (show |x/2| ≤ 1 by rw [abs_le]; constructor <;> linarith)
  have hv := Real.abs_exp_sub_one_sub_id_le
    (show |-x/2| ≤ 1 by rw [abs_le]; constructor <;> linarith)
  constructor
  · rw [abs_le] at hu hv ⊢
    constructor <;> linarith [sq_nonneg x]
  · have h := Real.exp_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx]) (n := 3) (by decide)
    rw [abs_of_nonneg hx] at h
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    have h₂ := Real.abs_exp_sub_one_sub_id_le (show |x| ≤ 1 by rwa [abs_of_nonneg hx])
    rw [abs_le] at h h₂ ⊢
    have ha := mul_le_mul_of_nonneg_left h₂.1 hx
    have hb := mul_le_mul_of_nonneg_left h₂.2 hx
    constructor <;> linarith [show 0 ≤ x^3 by positivity]

/-- Exact scalar sampled with the scheme's scalar weight. -/
noncomputable def sample (γ : ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  scalarStage (savWeight n) (exactSAV γ (t (n+1))) (exactSAV γ (t n))

/-- Consistency error in normalizing the exponential in the momentum equation. -/
noncomputable def offset (γ : ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  beta γ t n * sample γ t n - 1

/-- Integrated truncation error in the scalar equation. -/
noncomputable def defect (γ : ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  exactSAV γ (t (n+1))-exactSAV γ (t n)+(t (n+1)-t n)*γ*sample γ t n

/-- Backward Euler on the two starts, then the true CN average. The
hypothesis on the exponent follows from γ T = 1 for the paper's data. -/
theorem consistency {γ : ℝ} {t : ℕ → ℝ} {n : ℕ} (hγ : 0 ≤ γ)
    (hs : 0 ≤ t n) (hst : t n ≤ t (n+1)) (hT : γ*t (n+1) ≤ 1) :
    let x := (t (n+1)-t n)*γ
    |offset γ t n| ≤ x^2 ∧
      |defect γ t n| ≤ if n < 2 then x^2 else 2*x^3 := by
  let x := (t (n+1)-t n)*γ
  have hx := mul_nonneg (sub_nonneg.mpr hst) hγ
  have hx₁ : x ≤ 1 := by unfold x; linarith only [hT,mul_nonneg hγ hs]
  have het : |exactSAV γ (t (n+1))| ≤ 1 := by
    unfold exactSAV
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hs.trans hst)
  have hsamp : exactSAV γ (t n) = exactSAV γ (t (n+1))*Real.exp x := by
    unfold exactSAV x
    rw [← Real.exp_add]
    congr 1
    ring
  by_cases hn : n < 2
  · have hw : sample γ t n=exactSAV γ (t (n+1)) := by
      simp [sample,scalarStage,savWeight,hn]
    have hε : offset γ t n=0 := by
      rw [offset,hw,beta,if_pos hn,exactSAV,← Real.exp_add]
      simp
    refine ⟨by rw [hε,abs_zero]; exact sq_nonneg _,?_⟩
    have he : defect γ t n = exactSAV γ (t (n+1)) * (-(Real.exp x-1-x)) := by
      rw [defect,hw,hsamp]
      unfold x
      ring
    rw [if_pos hn,he,abs_mul,abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) het).trans
      (Real.abs_exp_sub_one_sub_id_le (by rw [abs_of_nonneg hx]; exact hx₁))
  · have hε : offset γ t n=(Real.exp (-x/2)+Real.exp (x/2))/2-1 := by
      have h₁ : beta γ t n * exactSAV γ (t (n+1))=Real.exp (-x/2) := by
        rw [beta,if_neg hn,exactSAV,← Real.exp_add]
        unfold x
        congr 1
        ring
      have h₂ : beta γ t n * exactSAV γ (t n)=Real.exp (x/2) := by
        rw [beta,if_neg hn,exactSAV,← Real.exp_add]
        unfold x
        congr 1
        ring
      rw [offset,sample,scalarStage,savWeight,if_neg hn,← h₁,← h₂]
      ring
    have hd : defect γ t n =
        exactSAV γ (t (n+1)) * (1-Real.exp x+x*((1+Real.exp x)/2)) := by
      rw [defect,sample,scalarStage,savWeight,if_neg hn,hsamp]
      unfold x
      ring
    have mid := midpoint_exp hx hx₁
    refine ⟨by rw [hε]; exact mid.1,?_⟩
    rw [if_neg hn,hd,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) het).trans mid.2

/-- Two signs of the CN propagation factor. The estimate handles
arbitrarily large, uniformly bounded feedback, including sign changes. -/
theorem damping_gap {v x M : ℝ} (hv : 1/2 ≤ v) (hx : 0 ≤ x)
    (hM : 1 ≤ M) (hcap : x ≤ 2*M) :
    |1-(1-v)*x| ≤ 1+v*x ∧ x ≤ M*(1+v*x-|1-(1-v)*x|) := by
  rcases le_total 0 (1-(1-v)*x) with hp | hp
  · rw [abs_of_nonneg hp]
    constructor
    · linarith
    · linarith only [mul_le_mul_of_nonneg_right hM hx]
  · rw [abs_of_nonpos hp]
    have h := mul_le_mul_of_nonneg_right hv hx
    constructor
    · linarith only [h]
    · have h₁ : 2 ≤ 1+v*x- -(1-(1-v)*x) := by linarith
      exact hcap.trans (by linarith only [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ M)])

/-- One step of the maximum estimate. There is no sum of the unweighted
midpoint offsets, even if the feedback changes sign in the CN propagator. -/
theorem damping_step {v x y M z old ε δ : ℝ} (hv : 1/2 ≤ v)
    (hy : 0 ≤ y) (hyx : y ≤ x) (hM : 1 ≤ M) (hcap : x ≤ 2*M)
    (recurrence : z-old+x*scalarStage v z old = -δ-y*ε) :
    |z| ≤ max |old| (M*|ε|)+|δ| := by
  let m := max |old| (M*|ε|)
  let a := 1-(1-v)*x
  let d := 1+v*x
  have hx := hy.trans hyx
  obtain ⟨had,hgap⟩ := damping_gap hv hx hM hcap
  have hd : 1 ≤ d := le_add_of_nonneg_right (mul_nonneg (by linarith) hx)
  have he : d*z=a*old-y*ε-δ := by
    unfold scalarStage at recurrence
    unfold d a
    linear_combination recurrence
  have hyε : y*|ε| ≤ (d-|a|)*m := by
    calc
      y*|ε| ≤ (M*(d-|a|))*|ε| :=
        mul_le_mul_of_nonneg_right (hyx.trans hgap) (abs_nonneg _)
      _ = (d-|a|)*(M*|ε|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr had)
  have h₁ : |a| * |old| ≤ |a| * m :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  have h₂ := abs_sub (a*old-y*ε) δ
  rw [← he,abs_mul,abs_of_nonneg (by linarith : 0 ≤ d)] at h₂
  have h₃ := abs_sub (a*old) (y*ε)
  rw [abs_mul,abs_mul,abs_of_nonneg hy] at h₃
  change |z| ≤ m+|δ|
  apply le_of_mul_le_mul_left _ (show 0 < d by linarith)
  linarith only [h₁,h₂,h₃,hyε,mul_le_mul_of_nonneg_right hd (abs_nonneg δ)]

/-- The exponential normalization is bounded on the paper's time interval. -/
theorem beta_bounds {t : ℕ → ℝ} {γ : ℝ} {n : ℕ} (hγ : 0 ≤ γ)
    (hs : 0 ≤ t n) (hst : t n ≤ t (n+1)) (hT : γ*t (n+1) ≤ 1) :
    1 ≤ beta γ t n ∧ beta γ t n ≤ Real.exp 1 := by
  unfold beta
  rw [Real.one_le_exp_iff,Real.exp_le_exp]
  split
  · exact ⟨mul_nonneg hγ (hs.trans hst),hT⟩
  · exact ⟨mul_nonneg hγ (by linarith),by linarith [mul_le_mul_of_nonneg_left hst hγ]⟩

/-- The coefficient produced by eliminating the Oseen predictor satisfies
an absolute bound depending only on the initial energy. -/
theorem feedback_bound {k c γ b D E : ℝ} (hk : 0 ≤ k) (hc : k ≤ 2*c)
    (hkγ : k*γ ≤ 1) (hb : 1 ≤ b) (hb₁ : b ≤ Real.exp 1)
    (hD : 0 ≤ D) (hE : c^2*D ≤ E) :
    k*γ+k*c*b*D*b ≤ 2*(1+Real.exp 1^2*E) := by
  have hc₀ : 0 ≤ c := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ c*b^2*D by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith : 0 ≤ b) hb₁ 2) (show 0 ≤ c^2*D by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hE (sq_nonneg (Real.exp 1))
  linarith only [hkγ,h₁,h₂,h₃]

/-- The integrated scalar error equation from the actual Oseen work. -/
theorem feedback_equation {γ : ℝ} {t : ℕ → ℝ} {n : ℕ} {s prev work c D : ℝ}
    (hs : s-prev+(t (n+1)-t n)*γ*scalarStage (savWeight n) s prev =
      (t (n+1)-t n)*beta γ t n*work)
    (hw : work = -c*D*(beta γ t n*scalarStage (savWeight n) s prev-1)) :
    let k := t (n+1)-t n
    let y := k*c*beta γ t n*D
    let z := s-exactSAV γ (t (n+1))
    let old := prev-exactSAV γ (t n)
    z-old+(k*γ+y*beta γ t n)*scalarStage (savWeight n) z old =
      -defect γ t n-y*offset γ t n := by
  rw [hw] at hs
  dsimp only [defect,offset,sample,scalarStage]
  unfold scalarStage at hs
  linear_combination hs

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {N cut : ℕ} {t : ℕ → ℝ} {ν γ : ℝ} {u₀ : V}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {U P : ℕ → V} {S : ℕ → ℝ}
    (sol : WeightedTrajectory N cut t ν γ u₀ J B U P S)

/-- A uniform bound for half the nondimensional damping, independent of
the predictor, finite element space and number of time steps. -/
noncomputable def cap (u₀ : V) := 1+Real.exp 1^2*(‖u₀‖^2+1)

/-- The endpoint error in the actual SAV component. -/
noncomputable def error (γ : ℝ) (t S : ℕ → ℝ) (n : ℕ) :=
  S n - exactSAV γ (t n)

/-- Error in the coefficient multiplying the convection term. -/
noncomputable def deviation (γ : ℝ) (t S : ℕ → ℝ) (n : ℕ) :=
  beta γ t n * scalarStage (savWeight n) (S (n+1)) (S n) - 1

include sol

/-- Uniform scalar estimate for each step inside the initial interval.
The exact solution and the Taylor defects are fixed functions, not free data. -/
theorem initial_step (hν : 0 ≤ ν) (hγ : 0 ≤ γ) {n : ℕ} (hn : n < cut)
    (hT : γ*t (n+1) ≤ 1) :
    |error γ t S (n+1)| ≤
      max |error γ t S n| (cap u₀*|offset γ t n|)+|defect γ t n| := by
  have hn' := hn.trans_le sol.last
  have hs := sol.time_nonneg hn'.le
  have ht := sol.inc n hn'
  have hb := beta_bounds hγ hs ht.le hT
  obtain ⟨w,_,hD,hE,hw,_⟩ := sol.initial_work hν hn
  have heq := feedback_equation (sol.advance n hn').scalar hw
  have hθ := weights_bounds cut hs ht
  have hk := sub_nonneg.mpr ht.le
  have hc := mul_le_mul_of_nonneg_right hθ.1.1 hk
  have hc' : t (n+1)-t n ≤ 2*(velocityWeight cut t n*(t (n+1)-t n)) := by linarith
  have hkγ : (t (n+1)-t n)*γ ≤ 1 := by linarith only [hT,mul_nonneg hγ hs]
  have h₀ := sol.stable hν hγ hn'.le
  have hm := feedback_bound hk hc' hkγ hb.1 hb.2 hD
    (hE.trans (by linarith only [h₀,sq_nonneg (S n)] : ‖U n‖^2 ≤ ‖u₀‖^2+1))
  have hcap : 1 ≤ cap u₀ := le_add_of_nonneg_right (by positivity)
  have hθ₀ : 0 ≤ velocityWeight cut t n := by linarith [hθ.1.1]
  have hb₀ : 0 ≤ beta γ t n := by linarith [hb.1]
  refine damping_step hθ.2.1 ?_ ?_ hcap hm heq
  · positivity
  · exact le_add_of_nonneg_of_le (mul_nonneg hk hγ)
      (le_mul_of_one_le_right (by positivity) hb.1)

/-- Scalar error on an arbitrary prefix with step upper bound K. Counting
the two Euler defects separately avoids an extra time step in the rate. -/
theorem initial_prefix (hν : 0 ≤ ν) (hγ : 0 ≤ γ) {m : ℕ} (hm : m ≤ cut)
    (hT : ∀ i < m, γ*t (i+1) ≤ 1) {K : ℝ} (bound : ∀ i < m, t (i+1)-t i ≤ K) :
    ∀ j ≤ m, |error γ t S j| ≤ (cap u₀+4)*(K*γ)^2 := by
  have hc : 1 ≤ cap u₀ := le_add_of_nonneg_right (by positivity)
  have main (j : ℕ) (hj : j ≤ m) :
      |error γ t S j| ≤ (cap u₀+(min j 2 : ℕ)+2*γ*t j)*(K*γ)^2 := by
    induction j with
    | zero =>
      have h0 : error γ t S 0=0 := by simp [error,exactSAV,sol.origin,sol.scalarInitial]
      rw [h0,abs_zero,sol.origin]
      exact mul_nonneg (by norm_num; linarith) (sq_nonneg _)
    | succ j ih =>
      have hj' : j < m := hj
      have hn := hj'.trans_le hm
      have hn' := hn.trans_le sol.last
      have hs := sol.time_nonneg hn'.le
      have ht := sol.inc j hn'
      have hk := sub_nonneg.mpr ht.le
      have h₁ := initial_step sol hν hγ hn (hT j hj')
      obtain ⟨hε,hδ⟩ := consistency hγ hs ht.le (hT j hj')
      have hx := mul_nonneg hk hγ
      have hk₂ := pow_le_pow_left₀ hx (mul_le_mul_of_nonneg_right (bound j hj') hγ) 2
      have hε' := mul_le_mul_of_nonneg_left (hε.trans hk₂) (by linarith : 0 ≤ cap u₀)
      have hmax := max_le (ih hj'.le) (hε'.trans
        (mul_le_mul_of_nonneg_right (by
          have hpos : 0 ≤ 2*γ*t j := by positivity
          have hcast : (0:ℝ) ≤ (min j 2 : ℕ) := by positivity
          linarith only [hpos,hcast]) (sq_nonneg (K*γ))))
      have hsum := h₁.trans (add_le_add hmax hδ)
      by_cases h : j < 2
      · rw [if_pos h] at hsum
        rw [min_eq_left (show j+1 ≤ 2 by omega),Nat.cast_add,Nat.cast_one]
        rw [min_eq_left h.le] at hsum
        have hp := mul_nonneg hx (sq_nonneg (K*γ))
        linarith only [hsum,hk₂,hp]
      · rw [if_neg h] at hsum
        rw [min_eq_right (show 2 ≤ j+1 by omega)]
        rw [min_eq_right (show 2 ≤ j by omega)] at hsum
        have hp := mul_le_mul_of_nonneg_left hk₂ hx
        linarith only [hsum,hp]
  intro j hj
  have ht : γ*t j ≤ 1 := by
    cases j with
    | zero => rw [sol.origin]; simp
    | succ j => exact hT j hj
  have hi : ((min j 2 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast min_le_right j 2
  exact (main j hj).trans (mul_le_mul_of_nonneg_right (by linarith only [ht,hi]) (sq_nonneg _))

/-- Local second order for both the scalar and the convective coefficient.
The prefix-to-current step ratio R is uniformly bounded on graded grids. -/
theorem initial_local_rate (hν : 0 ≤ ν) (hγ : 0 ≤ γ) {n : ℕ} (hn : n < cut)
    (hT : ∀ i ≤ n, γ*t (i+1) ≤ 1) {R : ℝ}
    (ratio : ∀ i ≤ n, t (i+1)-t i ≤ R*(t (n+1)-t n)) :
    |error γ t S (n+1)| + |deviation γ t S n| ≤
    ((1+Real.exp 1)*(cap u₀+4)*(R*γ)^2+γ^2)*(t (n+1)-t n)^2 := by
  let k := t (n+1)-t n
  let L := (cap u₀+4)*(R*k*γ)^2
  have est := initial_prefix sol hν hγ (m := n+1) hn
    (fun i hi => hT i (by omega)) (fun i hi => ratio i (by omega))
  have hp : |error γ t S (n+1)| ≤ L := est (n+1) le_rfl
  have ho : |error γ t S n| ≤ L := est n (Nat.le_succ _)
  have hn' := hn.trans_le sol.last
  have hs := sol.time_nonneg hn'.le
  have ht := sol.inc n hn'
  have hε := (consistency hγ hs ht.le (hT n le_rfl)).1
  have hb := beta_bounds hγ hs ht.le (hT n le_rfl)
  have hv := (weights_bounds cut hs ht).2
  let r := scalarStage (savWeight n) (error γ t S (n+1)) (error γ t S n)
  have hr : |r| ≤ L := by
    have hv₀ : 0 ≤ savWeight n := by linarith [hv.1]
    unfold r scalarStage
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hv₀,abs_of_nonneg (sub_nonneg.mpr hv.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hp hv₀)
      (mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr hv.2))).trans_eq (by ring)
  have he : deviation γ t S n=beta γ t n*r+offset γ t n := by
    unfold deviation r error offset sample scalarStage
    ring
  have h₁ := abs_add_le (beta γ t n*r) (offset γ t n)
  rw [← he,abs_mul,abs_of_nonneg (by linarith [hb.1] : 0 ≤ beta γ t n)] at h₁
  have h₂ := h₁.trans (add_le_add (mul_le_mul hb.2 hr (abs_nonneg _)
    (Real.exp_pos _).le) hε)
  apply (add_le_add hp h₂).trans_eq
  unfold L k
  ring

end CNSAV.SAV
