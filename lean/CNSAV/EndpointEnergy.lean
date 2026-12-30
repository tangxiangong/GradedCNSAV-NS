import CNSAV.EndpointAlgorithm
import CNSAV.FamilyPreparation
import CNSAV.PhysicalProjection
import CNSAV.PhysicalSpaces
import CNSAV.LinearResolution
import CNSAV.ProjectionProfile
import CNSAV.RitzTheory

/-! Mixed solvability, auxiliary uniqueness and joint energy on arbitrary positive partitions. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {N j n : ℕ} {t : ℕ → ℝ} {U Y : ℕ → l.space.mass} {S : ℕ → ℝ}

/-- The stream function, the two velocity responses and their mean-zero
multipliers are unique for each mixed step. This includes the reconstructed
response in the prediction window. -/
theorem Level.EndpointStep.unique (st : Stable l.space.pair A)
    (h : PositivePartition N j t) (hn : n < N)
    {q p b q' p' b' : Scalar Ω} {u w u' w' : l.space.mass}
    (v : l.EndpointStep j t T U Y S n q u w p b)
    (v' : l.EndpointStep j t T U Y S n q' u' w' p' b') :
    q=q' ∧ u=u' ∧ w=w' ∧ p=p' ∧ b=b' := by
  have hq := (l.unique_stream _).unique v.1 v'.1
  subst q'
  have hk := mul_pos (h.weights hn).1 (sub_pos.mpr (h.inc n hn))
  have hw : w=w' := stokesShift_injective l.space.identify hk.le zero_le_one
    (v.2.response.trans v'.2.response.symm)
  subst w'
  have hu : u=u' := sub_left_inj.mp (v.2.update.symm.trans v'.2.update)
  subst u'
  exact ⟨rfl,rfl,rfl,Pair.Balance.unique st v.2.first v'.2.first,
    Pair.Balance.unique st v.2.second v'.2.second⟩

/-- Full per-step and cumulative laws for a mixed solve on arbitrary
positive intervals. The gradient and initial mass are the physical ones.
All equalities are restricted to computed indices. -/
structure Level.StepLaws (l : Level Ω A e) (x : Velocity Ω) (T : ℝ) (N j : ℕ)
    (t : ℕ → ℝ) (U Y : ℕ → l.space.mass) (S : ℕ → ℝ) : Prop where
  /-- Uniqueness of the endpoint velocities, scalar and stage predictors. -/
  unique : ∀ U' Y' S', l.EndpointScheme N j t T x U' Y' S' →
    (∀ i ≤ N, U i=U' i ∧ S i=S' i) ∧ ∀ i < N, Y i=Y' i
  /-- The two responses, stream function and multipliers at each step. -/
  auxiliary : ∀ n < N, ∃ q u w p b, l.EndpointStep j t T U Y S n q u w p b ∧
    l.EndpointIdentities j t T U Y S n q u w p b ∧
    ∀ q' u' w' p' b', l.EndpointStep j t T U Y S n q' u' w' p' b' →
      q=q' ∧ u=u' ∧ w=w' ∧ p=p' ∧ b=b'
  /-- The Oseen solve, Schur denominator and linear identities. -/
  linear : ∀ n < N, LinearResolution j t 1 (1/T) l.space.identify l.convection U Y S n
  /-- Joint energy identity, with independent velocity and scalar jumps. -/
  joint : ∀ n < N,
    let θ := velocityWeight j t n
    let Q := stage θ (U (n+1)) (U n)
    let σ := scalarStage (savWeight n) (S (n+1)) (S n)
    ‖U (n+1)‖^2+S (n+1)^2-(‖U n‖^2+S n^2)+(2*θ-1)*‖U (n+1)-U n‖^2+
      (2*savWeight n-1)*(S (n+1)-S n)^2+
      2*(t (n+1)-t n)*(‖grad Ω (Q : Velocity Ω)‖^2+(1/T)*σ^2)=0
  /-- Dissipation bounded by the original, unprojected mass and unit scalar. -/
  dissipation : ∀ m ≤ N,
    ‖U m‖^2+S m^2+2*∑ i ∈ Finset.range m, (t (i+1)-t i)*
      (‖grad Ω (stage (velocityWeight j t i) (U (i+1)) (U i) : l.space.mass).val‖^2+
        (1/T)*(scalarStage (savWeight i) (S (i+1)) (S i))^2) ≤ ‖x‖^2+1

/-- Derive every law from the actual mixed equations, with the same
convection work in the two tests and no upper bound on a time step. -/
theorem Level.EndpointScheme.laws (sol : l.EndpointScheme N j t T x U Y S)
    (alg : l.Algorithm T x) (ht : 0 < T) (h : PositivePartition N j t) :
    l.StepLaws x T N j t U Y S := by
  have z := sol.projected ht h
  refine ⟨fun _ _ _ => alg.unique h _ _ _ _ _ _ sol,?_,
    fun _ => z.resolution zero_le_one (one_div_pos.mpr ht).le,?_,?_⟩
  · intro i hi
    obtain ⟨q,u,w,p,b,s⟩ := sol.advance i hi
    exact ⟨q,u,w,p,b,s,alg.identities h _ _ _ _ _ _ _ _ _ hi s,
      fun _ _ _ _ _ => Level.EndpointStep.unique alg.stable h hi s⟩
  · intro i hi
    have e := (z.advance i hi).energy
    dsimp only [ContinuousLinearMap.coe_coe] at e
    have test (v : l.space.mass) :
        ⟪stokesOperator l.space.identify v,v⟫=‖grad Ω (v : Velocity Ω)‖^2 := by
      calc
        _ = stiffnessForm l.space.identify v v := test_stokesOperator _ v v
        _ = ‖l.space.identify.symm v‖^2 := stiffnessForm_norm _ v
        _ = _ := by rw [l.gradient]
    rw [test,one_mul] at e
    exact e
  · intro m hm
    have b : ‖l.projectTo x‖^2 ≤ ‖x‖^2 := projected_budget l.space.mass.subtypeₗᵢ x
    have p := (z.dissipation hm).trans (add_le_add_right b (1:ℝ))
    simp only [one_mul] at p
    simp only [l.gradient]
    exact p

/-- The original maximum-index switch on arbitrary positive time steps,
including an array consisting of just the two startup intervals. -/
def Level.ArbitrarySteps (l : Level Ω A e) (x : Velocity Ω) (T : ℝ) : Prop :=
  ∀ (N : ℕ) (t : ℕ → ℝ), 2 ≤ N → t 0=0 → (∀ i < N, t i < t (i+1)) → ∀ d : ℝ,
    let j := cutoff (N-2) t d
    PredictionMask N j t d ∧ (∃ U Y S, l.EndpointScheme N j t T x U Y S) ∧
      ∀ U Y S, l.EndpointScheme N j t T x U Y S → l.StepLaws x T N j t U Y S

/-- The algorithm determines a unique run and the physical energy
identities on each positive array, before any grading restriction. -/
theorem Level.Algorithm.arbitrary (alg : l.Algorithm T x) (ht : 0 < T) :
    l.ArbitrarySteps x T := by
  intro N t hN hz inc d
  obtain ⟨h,mask⟩ := positive_cutoff hN hz inc d
  exact ⟨mask,alg.exists_run h,fun _ _ _ s => s.laws alg ht h⟩

/-- Stationary inputs suffice for all orders of the projection and
product inequalities, solvability and joint energy. The same level
works for every order and is constructed before the mass datum,
damping horizon and arbitrary positive time nodes are chosen. -/
theorem ClassicalResults.discretization (lib : ClassicalResults Ω) (hκ : 1 ≤ κ) (hb : 0 < β) :
    ∃ (A : ℝ) (B : Radii Ω) (K : Velocity Ω →L[ℝ] Velocity Ω) (σ : Ioo (0:ℝ) (1/2) → ℝ),
      1 ≤ A ∧ (∀ x, Stokes x (K x)) ∧
      ∀ (e : Element) (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h κ),
        InfSup mesh e β → ∃ l : Level Ω A e, l.onMesh mesh ∧ Conforming.Description l ∧
          l.RitzTheory ∧ (∀ r : Ioo (0:ℝ) (1/2), l.FractionalBounds K r (σ r) B.b) ∧
          ∀ (x : Velocity Ω) (T : ℝ), 0 < T → l.Algorithm T x ∧ l.ArbitrarySteps x T := by
  obtain ⟨B,C,M,A,K,p,b,ref,hs,sol⟩ := Literature.prepare lib hκ hb quarter_order
  have one := p.one.trans b.lower
  obtain ⟨σ,orders⟩ := Literature.all_orders lib B one hb ref sol
  refine ⟨A,B,K,σ,one,sol,?_⟩
  intro e n h mesh inf
  obtain ⟨l,hm,hinf,m⟩ := p.level b quarter_order hb sol hs ref mesh inf
  exact ⟨l,hm,Conforming.describe l,m.ritz,orders e l hinf,fun x _ ht =>
    ⟨m.algorithm ht x,(m.algorithm ht x).arbitrary ht⟩⟩

end CNSAV.Domain
