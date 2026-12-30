import CNSAV.PositiveRates
import CNSAV.SemidiscreteError
import CNSAV.EndpointEnergy
import CNSAV.MinimumCells
import CNSAV.PhysicalTriangulation

/-! The physical bounds of the main theorem for the endpoint equations, with one time constant and the original mesh data. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {c : TimeChoice} {D h : ℝ} {w : MixedPath l x}

/-- Physical error estimates for the mixed velocity and scalar on the given
nodes. The same temporal constant applies at every loss exponent, including
on the two Euler intervals. The summand for a partial interval is weighted
by the actual length of its intersection with the observation window. -/
structure Level.ErrorBounds (w : MixedPath l x) (f : ℝ → Velocity Ω)
    (N : ℕ) (t : ℕ → ℝ) (T d : ℝ) (U : ℕ → l.space.mass) (S : ℕ → ℝ)
    (h ε C D : ℝ) : Prop where
  /-- Maximum stability and dissipation of all computed nodes. -/
  stability :
    (Finset.Icc 1 (N+2)).sup' (Finset.nonempty_Icc.mpr (by omega))
      (fun i => t i*‖grad Ω (U i : Velocity Ω)‖^2)+
      (∑ i ∈ Finset.range (N+2), k t (i+1)*‖grad Ω (U (i+1) : Velocity Ω)‖^2) ≤ C
  /-- Weighted mass, inverse Stokes and stage error estimate. -/
  energy : ∀ m, 1 ≤ m → m ≤ N+2 →
    let E := fun i => U i-w.velocity (t i)
    ‖grad Ω ((Paper.stokes l.space.identify).symm (E m) : Velocity Ω)‖^2+
      t m*‖(E m : Velocity Ω)‖^2+
      (∑ n ∈ Finset.range m, k t (n+1)*(‖(E (n+1) : Velocity Ω)‖^2+
        t (n+1)*‖grad Ω (↑(stageValue (cutoff N t d) t E (n+1)) : Velocity Ω)‖^2))
      ≤ C*(k t m)^4*(t m)^(-(3:ℝ))
  /-- Nodal velocity, scalar and gradient, with no singular scalar weight. -/
  nodes : ∀ m, 1 ≤ m → m ≤ N+2 →
    ‖(U m : Velocity Ω)-↑(w.velocity (t m))‖ ≤ C*(k t m)^2*(t m)^(-(2:ℝ)) ∧
    |S m-Real.exp (-(1/T)*t m)| ≤ C*(k t m)^2 ∧
    ‖grad Ω (↑(U m)-↑(w.velocity (t m)))‖ ≤ C*(k t m)^2*(t m)^(-(5/2:ℝ))
  /-- Stage gradient against the true midpoint, pointwise and on every suffix. -/
  midpoints : ∀ m, 1 ≤ m → m ≤ N+2 →
    let Q := fun i => stageValue (cutoff N t d) t U i-w.velocity ((t (i-1)+t i)/2)
    ‖grad Ω (Q m : Velocity Ω)‖ ≤ C*(k t m)^2*(t m)^(-(5/2:ℝ)) ∧
    Real.sqrt (∑ i ∈ Finset.Icc m (N+2), k t i*‖grad Ω (Q i : Velocity Ω)‖^2) ≤
      C*(k t m)^2*(t m)^(-(2:ℝ))
  /-- Nodal error with respect to the continuous weak solution. -/
  total : ∀ m, 1 ≤ m → m ≤ N+2 →
    ‖(U m : Velocity Ω)-f (t m)‖ ≤
      D*h^(2-2*ε)*(t m)^(-1+ε)+C*(k t m)^2*(t m)^(-(2:ℝ))
  /-- Order two in the maximum increment for any positive observation time. -/
  positive : ∀ a ∈ Ioc 0 T, ∀ m, 1 ≤ m → m ≤ N+2 → a ≤ t m →
    ‖(U m : Velocity Ω)-↑(w.velocity (t m))‖ ≤ C*a^(-(2:ℝ))*(meshStep N t)^2 ∧
    ‖grad Ω (↑(U m)-↑(w.velocity (t m)))‖ ≤ C*a^(-(5/2:ℝ))*(meshStep N t)^2 ∧
    ‖grad Ω (↑(stageValue (cutoff N t d) t U m)-↑(midAt t w.velocity m))‖ ≤
      C*a^(-(5/2:ℝ))*(meshStep N t)^2 ∧
    |S m-Real.exp (-(1/T)*t m)| ≤ C*(meshStep N t)^2 ∧
    ‖(U m : Velocity Ω)-f (t m)‖ ≤ D*a^(-1+ε)*h^(2-2*ε)+C*a^(-(2:ℝ))*(meshStep N t)^2
  /-- Integrated error on every physical window, including unaligned windows. -/
  integrated : ∀ a ∈ Ioc 0 T,
    Real.sqrt (∑ i ∈ Finset.Icc 1 (N+2), volume.real (Ioc (t (i-1)) (t i) ∩ Ioc a T)*
      ‖grad Ω (↑(stageValue (cutoff N t d) t U i)-↑(midAt t w.velocity i))‖^2) ≤
      C*a^(-(2:ℝ))*(meshStep N t)^2

private theorem common_constant (r : TimeConstants) :
    ∃ C : ℝ, 0 < C ∧ r.stability ≤ C ∧ r.energy ≤ C ∧ |r.mass| ≤ C ∧
      |r.gradient| ≤ C ∧ |r.scalar| ≤ C ∧ |r.midpoint| ≤ C ∧ |r.integrated| ≤ C := by
  obtain ⟨C,hC⟩ := (show Set.Finite ({1,r.stability,r.energy,|r.mass|,|r.gradient|,
    |r.scalar|,|r.midpoint|,|r.integrated|} : Set ℝ) by simp).bddAbove
  simp only [mem_upperBounds,Set.mem_insert_iff,Set.mem_singleton_iff,
    or_imp,forall_and,forall_eq] at hC
  exact ⟨C,zero_lt_one.trans_le hC.1,hC.2⟩

private theorem endpoint_bounds (a : l.RatesAt x f T α G d c ε D)
    (he : ε < 1/2) (w : MixedPath l x) (z : PredictedRun l g x d) (small : g.size ≤ c.step)
    (hc : c.rates.stability ≤ C ∧ c.rates.energy ≤ C ∧ |c.rates.mass| ≤ C ∧
      |c.rates.gradient| ≤ C ∧ |c.rates.scalar| ≤ C ∧ |c.rates.midpoint| ≤ C ∧
      |c.rates.integrated| ≤ C) :
    Level.ErrorBounds w f g.N g.t T d z.U z.S l.size ε C (|D|+1) := by
  obtain ⟨hs,hE,hM,hG,hS,hQ,hI⟩ := hc
  have hh := (l.triangulation.shape l.triangulation.largest.choose).pos
  have hD : |D| ≤ |D|+1 := le_add_of_nonneg_right zero_le_one
  have bounded {y : ℝ} (hy : |y| ≤ C) : y ≤ C := (le_abs_self _).trans hy
  have rates := a.fully g w z small
  refine ⟨(a.maximum w z small).trans hs,?_,?_,?_,?_,?_,?_⟩
  · intro m hm hi E
    have ht := g.grid.grading.time_pos hm hi
    apply (a.weighted_error w z small hm hi).trans
    gcongr
  · intro m hm hi
    have ht := g.grid.grading.time_pos hm hi
    refine ⟨(rates.velocity m hm hi).trans ?_,(rates.scalar m hm hi).trans ?_,
      (a.gradients w z small hm hi).1.trans ?_⟩
    · gcongr
      exact bounded hM
    · gcongr
      exact bounded hS
    · gcongr
      exact bounded hG
  · intro m hm hi Q
    have ht := g.grid.grading.time_pos hm hi
    obtain ⟨_,h₁,h₂⟩ := a.gradients w z small hm hi
    refine ⟨h₁.trans ?_,h₂.trans ?_⟩
    · gcongr
      exact bounded hQ
    · gcongr
      exact bounded hI
  · intro m hm hi
    have ht := g.grid.grading.time_pos hm hi
    apply (rates.total m hm hi).trans
    gcongr
    · exact (le_abs_self _).trans hD
    · exact bounded hM
  · rintro s ⟨hs₀,_⟩ m hm hi ht
    obtain ⟨h₁,h₂,h₃,h₄⟩ := a.positive w z small hs₀ hm hi ht
    have h₅ := a.positive_total w z small he hs₀ hm hi ht
    refine ⟨h₁.trans ?_,h₂.trans ?_,h₃.trans ?_,h₄.trans ?_,h₅.trans ?_⟩ <;>
      unfold Schedule.size <;> gcongr
  · rintro s ⟨hs₀,hsT⟩
    apply (a.positive_stages w z small hs₀ hsT).trans
    unfold Schedule.size
    gcongr

/-- Physical conclusions at a single spatial level and every graded
time partition. The diameter h, threshold τ₀, temporal bound C and
spatial coefficient function D are the ones passed by the family theorem.
The spatial estimate also covers all solutions on the finite interval. -/
def Level.EndpointConclusions (l : Level Ω A e) (x : Velocity Ω) (f : ℝ → Velocity Ω)
    (T d α L R h τ₀ C : ℝ) (D : Ioo (0:ℝ) (1/2) → ℝ) : Prop :=
  Conforming.Description l ∧ l.Algorithm T x ∧ l.ArbitrarySteps x T ∧ l.IntervalAgreement x T ∧
  (∀ ε : Ioo (0:ℝ) (1/2), l.SpatialAccuracy x T h ε (D ε)) ∧
  ∃ w : MixedPath l x, w.Laws T ∧ (∀ v : MixedPath l x, v=w) ∧
    (∀ ε : Ioo (0:ℝ) (1/2), ∀ s ∈ Ioc 0 T,
      ‖f s-(w.velocity s : Velocity Ω)‖ ≤ D ε*h^(2-2*(ε:ℝ))*s^(-1+(ε:ℝ))) ∧
    ∀ (N : ℕ) (t : ℕ → ℝ), 0 < N → t 0=0 → t (N+2)=T →
      (∀ i < N+2, t i < t (i+1)) → t 1=(meshStep N t)^(1/(1-α)) →
      (∀ i, 1 ≤ i → i < N+2 →
        L*((t i/T)^α*meshStep N t) ≤ t (i+1)-t i ∧
        t (i+1)-t i ≤ R*((t i/T)^α*meshStep N t)) →
      let j := cutoff N t d
      PredictionMask (N+2) j t d ∧ j < N+2 ∧
      (∃ U Y S, l.EndpointScheme (N+2) j t T x U Y S) ∧
      ∀ U Y S, l.EndpointScheme (N+2) j t T x U Y S →
        meshStep N t ≤ τ₀ → ∀ ε : Ioo (0:ℝ) (1/2),
        Level.ErrorBounds w f N t T d U S h ε C (D ε)

/-- All estimates for the actual triangulation, original time nodes and
mixed endpoint solves with separate lower and upper grading constants.
The array has N+3 entries including zero. A single time constant applies
to the fixed datum at all losses on every mesh. -/
def ManuscriptConclusion (x : Velocity Ω) (κ β T d α L R : ℝ) : Prop :=
  ∃ (f : ℝ → Velocity Ω) (A τ₀ C : ℝ) (D : Ioo (0:ℝ) (1/2) → ℝ),
    PhysicalSolution x T f ∧ 0 < τ₀ ∧ 0 < C ∧ (∀ ε, 0 < D ε) ∧
    ∀ (e : Element) (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h κ),
      InfSup mesh e β → ∃ l : Level Ω A e, l.onMesh mesh ∧
        l.EndpointConclusions x f T d α L R h τ₀ C D

/-- Specialize the uniform result to the physical time nodes, construct
the switch and mixed equations, then estimate every endpoint solution. -/
theorem UniformConvergence.endpoints {L : ℝ} (hl : 0 < L) (R : ℝ)
    (h : UniformConvergence x κ β T d α (max 1 (max R L⁻¹)))
    (hd : 0 < d) (hdT : d < T) (lo : (3:ℝ)/4 < α) (hi : α < 1) :
    ManuscriptConclusion x κ β T d α L R := by
  let G := max 1 (max R L⁻¹)
  have hG : 1 ≤ G := le_max_left _ _
  have hR : R ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have hL : L⁻¹ ≤ G := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨f,A,c,D,_,_,_,_,_,_,_,_,hf,_,all⟩ := h
  obtain ⟨C,hC,hc⟩ := common_constant c.rates
  refine ⟨f,A,c.step,C,fun ε => |(D ε).bound ε T|+1,hf,c.positive,hC,
    fun ε => by positivity,?_⟩
  intro e n h mesh inf
  obtain ⟨l,hm,hs⟩ := all e n h mesh inf
  obtain ⟨w⟩ := hs.mixed
  refine ⟨l,hm,hs.elements,hs.algorithm,hs.algorithm.arbitrary (hd.trans hdT),hs.interval,
    fun ε => (hs.integral ε).accuracy ε.property hf hs.interval w hm.1,
    w,hs.reference w,fun v => hs.unique v w,?_,?_⟩
  · intro ε s ht
    have hh := (l.triangulation.shape l.triangulation.largest.choose).pos
    have hp := ht.1
    rw [← hm.1]
    apply ((hs.estimates ε ε.property).spatial w s ht).trans
    gcongr
    exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  intro N t hN hz hf' inc first ratios j
  have upper (i : ℕ) (hi : 1 ≤ i) (hi' : i < N+2) :
      t (i+1)-t i ≤ G*(t i/T)^α*meshStep N t := by
    have hp : 0 ≤ (t i/T)^α*meshStep N t := by
      have hi₀ : 0 ≤ t i := hz ▸ nodes_mono inc (Nat.zero_le i) hi'.le
      have hT := hd.trans hdT
      have hk : 0 < meshStep N t :=
        (sub_pos.mpr (inc i hi')).trans_le (Finset.le_sup'
          (fun m => t (m+1)-t m) (Finset.mem_range.mpr hi'))
      positivity
    rw [mul_assoc]
    exact (ratios i hi hi').2.trans (mul_le_mul_of_nonneg_right hR hp)
  have lower (i : ℕ) (hi : 1 ≤ i) (hi' : i < N+2) :
      (t i/T)^α*meshStep N t ≤ G*(t (i+1)-t i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hL (sub_pos.mpr (inc i hi')).le)
    exact (le_inv_mul_iff₀ hl).mpr (ratios i hi hi').1
  let g := Schedule.ofNodes N t hN hz hf' inc lo hi hG first upper lower
  refine ⟨(g.mask d).2,g.grid.cutoff_lt hdT,hs.algorithm.exists_run (g.mask d).1,?_⟩
  intro U Y S sol small ε
  let z : PredictedRun l g x d := Level.EndpointScheme.run (g := g) (d := d) sol
  rw [← hm.1]
  exact endpoint_bounds (hs.estimates ε ε.property) ε.property.2 w z small hc

/-- Main endpoint theorem from the single collection of classical
results. L and R are the two comparison constants for the time steps.
All regularity, smallness and consistency of the discretizations are
derived in the proof. -/
theorem ArticleInputs.manuscript (lib : ArticleInputs Ω) (hκ : 1 ≤ κ) (hb : 0 < β)
    (hx : x ∈ free Ω) (hd : 0 < d) (hdT : d < T)
    (lo : (3:ℝ)/4 < α) (hi : α < 1) {L : ℝ} (hl : 0 < L) (R : ℝ) :
    ManuscriptConclusion x κ β T d α L R :=
  UniformConvergence.endpoints hl R (lib.convergence hκ hb hx hd hdT lo hi _) hd hdT lo hi

/-- The same theorem with only the three remaining external statements
of the independent background verification supplied by the caller. -/
theorem manuscript (lit : Literature Ω) (hκ : 1 ≤ κ) (hb : 0 < β)
    (hx : x ∈ free Ω) (hd : 0 < d) (hdT : d < T)
    (lo : (3:ℝ)/4 < α) (hi : α < 1) {L : ℝ} (hl : 0 < L) (R : ℝ) :
    ManuscriptConclusion x κ β T d α L R :=
  UniformConvergence.endpoints hl R (convergence lit hκ hb hx hd hdT lo hi _) hd hdT lo hi

open Metric

/-- Apply the endpoint theorem directly to a conforming list of triangles
with the geometric inball bound κ. The uniform inf-sup constant is
constructed before choosing the mesh. The spatial threshold ρ only
ensures that Taylor–Hood has at least three triangles. There is no
relation between the time and space thresholds. -/
theorem ArticleInputs.geometric_manuscript (lib : ArticleInputs Ω) (hk : 1 ≤ κ)
    (hx : x ∈ free Ω) (hd : 0 < d) (hdT : d < T)
    (lo : (3:ℝ)/4 < α) (hi : α < 1) {L : ℝ} (hl : 0 < L) (R : ℝ) :
    ∃ (β ρ : ℝ) (f : ℝ → Velocity Ω) (A τ₀ C : ℝ) (D : Ioo (0:ℝ) (1/2) → ℝ),
      0 < β ∧ 0 < ρ ∧ PhysicalSolution x T f ∧ 0 < τ₀ ∧ 0 < C ∧ (∀ ε, 0 < D ε) ∧
      ∀ (e : Element) (n : ℕ) (h : ℝ) (elem : Fin n → Triangle),
        (⋃ i, (elem i).cell)=closure Ω.region →
        Pairwise (fun i j => Disjoint (interior (elem i).cell) (interior (elem j).cell)) →
        (∀ i j, i ≠ j → (elem i).cell ∩ (elem j).cell=
          convexHull ℝ ((elem i).map '' vertices ∩ (elem j).map '' vertices)) →
        (∀ i, diam (elem i).cell ≤ h) → (∃ i, diam (elem i).cell=h) →
        (∀ i, (elem i).Regular h κ) → (e=.mini ∨ 3 ≤ n ∨ h < ρ) →
        ∃ mesh : Triangulation Ω n h (affineBound κ), mesh.elem=elem ∧ InfSup mesh e β ∧
          (∀ i, (mesh.elem i).Regular h (8*affineBound κ)) ∧
          ∃ l : Level Ω A e, l.onMesh mesh ∧ l.EndpointConclusions x f T d α L R h τ₀ C D := by
  have ha : 1 ≤ affineBound κ := (by norm_num : (1:ℝ) ≤ 2).trans (affineBound_two κ)
  obtain ⟨β,ρ,hb,hr,stable⟩ := Mixed.fine_meshes Ω ha
  obtain ⟨f,A,τ₀,C,D,hf,hτ,hC,hD,est⟩ := lib.manuscript ha hb hx hd hdT lo hi hl R
  refine ⟨β,ρ,f,A,τ₀,C,D,hb,hr,hf,hτ,hC,hD,?_⟩
  intro e n h elem cover disjoint conforming diameter largest regular admissible
  obtain ⟨m,hm⟩ := Triangulation.of_regular hk elem cover disjoint conforming diameter largest regular
  have inf := stable e n h m admissible
  exact ⟨m,hm,inf,m.regular,est e n h m inf⟩

end CNSAV.Domain
