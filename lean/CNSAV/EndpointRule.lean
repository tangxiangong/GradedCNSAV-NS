import CNSAV.EndpointReconstruction
import CNSAV.ScalarScaling

/-! Saddle-point solves with the constraint on the new endpoint, and scalar elimination using the reaveraged first response. -/

namespace CNSAV.FEM
open Spatial
open scoped RealInnerProductSpace

variable {W M Q H V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Fields W} {K P : W →L[ℝ] W} {J : H ≃L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
    {C A h : ℝ}
variable {F : Forms X P M Q} {E : Pair F J ι}
    {p q : Q} {x y v w : V} {f g : W} {θ k c : ℝ}
variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V] [CompleteSpace Q]
    {u a a₀ : V} {β : ℝ}
variable [FiniteDimensional ℝ V] {N j n : ℕ} {t : ℕ → ℝ}
    {B : V →L[ℝ] V →L[ℝ] V} {U Y : ℕ → V} {S : ℕ → ℝ} {γ : ℝ}

/-- Mixed endpoint algorithm at one step. The two full responses
carry their pressure multipliers. On the predicted part the first
response is reconstructed from the Oseen endpoint and the second
response, including its pressure coordinates. -/
structure Pair.EndpointSolve (E : Pair F J ι) (θ k d γ β : ℝ) (u v y : V) (f : W)
    (s z : ℝ) (layer : Prop) (a₀ w : V) (p q : Q) : Prop where
  /-- The second response uses the full mass load. -/
  second : E.Balance (θ*k) w w (-f) q
  /-- The predicted part uses only an Oseen endpoint and the second response. -/
  early : layer → ∃ y₀ r, stage θ y₀ u=y ∧ E.Balance k (y₀-u) y (k • f) r ∧
      a₀=y₀+k • w ∧ p=r+k • q
  /-- The first right-hand side is solved separately only after prediction. -/
  late : ¬layer → E.Balance k (a₀-u) (stage θ a₀ u) 0 p
  /-- Scalar elimination evaluated at the reaveraged first response. -/
  scalar : z=(s+d*β*⟪f,ι (stage θ a₀ u)⟫)/(1+d*γ+(θ*k)*d*β^2*⟪f,ι w⟫)
  /-- Endpoint correction using the whole step. -/
  update : v=a₀-(k*(β*z)) • w

/-- Transfer the two Schur solves to endpoint and multiplier
coordinates. The load on the full velocity space is only required
to have the prescribed projection. -/
theorem Pair.endpoint_rule (b : Stable E A) (sol : WeightedTrajectory N j t 1 γ u J B U Y S)
    (hγ : 0 ≤ γ) (hn : n < N) (hf : project ι f=convectionLoad B t U Y n) :
    ∃ a₀ w p q, E.EndpointSolve (velocityWeight j t n) (t (n+1)-t n) (savWeight n*(t (n+1)-t n))
      γ (beta γ t n) (U n) (U (n+1)) (Y n) f (S n) (scalarStage (savWeight n) (S (n+1)) (S n))
      (n < j) a₀ w p q := by
  let θ := velocityWeight j t n
  let k := t (n+1)-t n
  let β := beta γ t n
  let z := scalarStage (savWeight n) (S (n+1)) (S n)
  let c := θ*k
  let L := stokesShift J 1 c
  have hb := weights_bounds j (sol.time_nonneg hn.le) (sol.inc n hn)
  have hk : 0 < k := sub_pos.mpr (sol.inc n hn)
  have hθ : 0 < θ := by unfold θ; linarith only [hb.1.1]
  obtain ⟨a,w,ha,hw,_,hz,hv,hy⟩ := sol.responses zero_le_one hγ hn
  have ha' : L a+c • project ι 0=U n := by rw [map_zero,smul_zero,add_zero]; exact ha
  obtain ⟨p,pa,_⟩ := Pair.endpoint_balance b hθ ha'
  rw [smul_zero] at pa
  have hw' : L w=project ι f := hw.trans hf.symm
  obtain ⟨q,pw,_⟩ := Pair.load_balance b hw'
  have he : stage θ (U (n+1)) (U n)=a-((θ*k)*(β*z)) • w := by
    rw [← mul_assoc]
    exact hv
  have he' := corrected_endpoint hθ he
  refine ⟨endpoint θ a (U n),w,p,q,pw,?_,?_,?_,he'⟩
  · intro h
    have hc' : L (Y n)+c • project ι f=U n := by rw [hf]; exact sol.oseen n h
    exact recover b hθ hc' (hy h).1 pa pw
  · intro _
    rw [stage_endpoint hθ]
    exact pa
  · rw [stage_endpoint hθ,← project_test,← project_test,hf]
    exact hz

end CNSAV.FEM
