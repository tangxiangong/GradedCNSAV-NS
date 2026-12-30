import CNSAV.MixedPath
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Semidiscrete solutions on a finite time interval

The projected equation is imposed only in the open interval. The mixed
equations may also be imposed at either endpoint using one-sided derivatives.
The velocity is determined on the closed interval and the pressure at every
time where the momentum equation is imposed. No values outside the interval
enter the uniqueness assertions.
-/

namespace CNSAV
open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace Paper
variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u v : ℝ → V} {T : ℝ}

/-- A velocity with initial value `u₀` solving the projected equation for
`J` and `B` in the interior of the time interval ending at `T`. -/
structure FlowOn (J : H ≃L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] V)
    (u₀ : V) (T : ℝ) (u : ℝ → V) : Prop where
  /-- Initial value at the left endpoint. -/
  initial : u 0 = u₀
  /-- Continuity up to both endpoints. -/
  cont : ContinuousOn u (Icc 0 T)
  /-- The Galerkin differential equation at every interior time. -/
  ode : ∀ s ∈ Ioo 0 T, HasDerivAt u (-stokesOperator J (u s)-B (u s) (u s)) s

/-- A finite-time solution is precisely the restriction of any global
solution with the same datum. The polynomial field is Lipschitz on a ball
containing both compact trajectories, and its limiting value at zero gives
the one-sided derivative needed for Grönwall's inequality. -/
theorem Flow.interval_iff [FiniteDimensional ℝ V] (h : Flow J B u₀ v) (hT : 0 < T) :
    FlowOn J B u₀ T u ↔ EqOn u v (Icc 0 T) := by
  let F : V → V := fun y => -stokesOperator J y-B y y
  have smooth : ContDiff ℝ ∞ F :=
    (stokesOperator J).contDiff.neg.sub (B.contDiff.clm_apply contDiff_id)
  constructor
  · intro hu
    have h₀ : ContinuousWithinAt u (Icc 0 T) 0 := hu.cont 0 (left_mem_Icc.mpr hT.le)
    have du : ∀ s ∈ Ico 0 T, HasDerivWithinAt u (F (u s)) (Ici s) s := by
      intro s hs
      rcases hs.1.eq_or_lt with h₁ | h₁
      · subst s
        refine hasDerivWithinAt_Ici_of_tendsto_deriv
          (fun t ht => (hu.ode t ht).differentiableAt.differentiableWithinAt)
          (h₀.mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hT) ?_
        have hlim : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
          h₀.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Icc_self)
        apply (smooth.continuous.continuousAt.tendsto.comp hlim).congr'
        filter_upwards [Ioo_mem_nhdsGT hT] with t ht
        exact (hu.ode t ht).deriv.symm
      exact (hu.ode s ⟨h₁,hs.2⟩).hasDerivWithinAt
    have hc := (isCompact_Icc.image_of_continuousOn hu.cont).union
      (isCompact_Icc.image_of_continuousOn (h.cont.continuousOn (s := Icc 0 T)))
    obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn
      (smooth.continuous_fderiv (by simp)).continuousOn
    have lip : LipschitzOnWith C.toNNReal F (Metric.closedBall 0 R) :=
      (convex_closedBall ..).lipschitzOnWith_of_nnnorm_fderiv_le
        (fun y _ => smooth.differentiable (by simp) y)
        (fun y hy => NNReal.coe_le_coe.mp ((hC y hy).trans (Real.le_coe_toNNReal C)))
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
      (s := fun _ => Metric.closedBall 0 R) (fun _ _ => lip) hu.cont du
      (fun s hs => hR (Or.inl (mem_image_of_mem u (Ico_subset_Icc_self hs))))
      h.cont.continuousOn (fun s _ => (h.ode s).hasDerivWithinAt)
      (fun s hs => hR (Or.inr (mem_image_of_mem v (Ico_subset_Icc_self hs))))
      (hu.initial.trans h.initial.symm)
  · intro he
    refine ⟨(he (left_mem_Icc.mpr hT.le)).trans h.initial,h.cont.continuousOn.congr he,?_⟩
    intro s hs
    rw [he (Ioo_subset_Icc_self hs)]
    exact (h.ode s).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun _ ht => he ht)

end Paper

namespace FEM
open Spatial Paper
variable {W M Q H V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Fields W} {P D : W →L[ℝ] W} {J : H ≃L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
    {F : Forms X P M Q} {E : Pair F J ι} {G : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    [CompleteSpace W] [CompleteSpace V]
    {A T : ℝ} {S : Set ℝ} {x : W} {f g : ℝ → W} {p q : ℝ → Q}

/-- A velocity `f` and pressure `p` solving the mixed problem for pair `E`,
advecting projector `D` and datum `x` up to time `T`. The set `S` specifies
the times at which the equations are tested. -/
structure MixedEvolutionOn (E : Pair F J ι) (D : W →L[ℝ] W) (x : W)
    (T : ℝ) (S : Set ℝ) (f : ℝ → W) (p : ℝ → Q) : Prop where
  /-- Initial projection in the ambient velocity space. -/
  initial : f 0 = ι (project ι x)
  /-- Continuity of the velocity on the closed interval. -/
  cont : ContinuousOn f (Icc 0 T)
  /-- Conformity of each tested velocity and pressure. -/
  member : ∀ s ∈ S, f s ∈ E.vel ∧ p s ∈ E.pres
  /-- Discrete divergence equation on the specified times. -/
  constraint : ∀ s ∈ S, ∀ q ∈ E.pres, ⟪q,F.div (f s)⟫ = 0
  /-- Momentum tested in the full velocity space with an interval derivative. -/
  momentum : ∀ s ∈ S, ∃ z, HasDerivWithinAt f z (Icc 0 T) s ∧ ∀ v ∈ E.vel,
    ⟪z,v⟫+⟪X.adv (D (f s)) (f s),v⟫+⟪F.grad (f s),F.grad v⟫=⟪p s,F.div v⟫

/-- Solenoidal tests turn a finite-time mixed solution into a projected
solution. The kernel embedding recovers its velocity at all tested times. -/
theorem MixedEvolutionOn.projected [CompleteSpace H] (m : MixedEvolutionOn E D x T S f p)
    (hS : Ioo 0 T ⊆ S) (a : Galerkin X P D ι J G Z) :
    FlowOn J G (project ι x) T (fun s => project ι (f s)) ∧
    ∀ s ∈ S, ι (project ι (f s)) = f s := by
  have embed (s) (hs : s ∈ S) : ι (project ι (f s)) = f s := by
    obtain ⟨v,hv⟩ := (E.range _).mpr ⟨(m.member s hs).1,m.constraint s hs⟩
    rw [← hv,project_embed]
  refine ⟨⟨by rw [m.initial,project_embed],
    (project ι).continuous.comp_continuousOn m.cont,?_⟩,embed⟩
  intro s hs
  obtain ⟨z,hz,he⟩ := m.momentum s (hS hs)
  have hy : project ι z = -stokesOperator J (project ι (f s))-
      G (project ι (f s)) (project ι (f s)) := by
    apply ext_inner_right ℝ
    intro v
    have h := he (ι v) (E.member v)
    rw [E.constraint _ (m.member s (hS hs)).2] at h
    rw [inner_sub_left,inner_neg_left,test_stokesOperator,← E.test,← a.load,project_test,
      project_test,embed s (hS hs)]
    linarith only [h]
  rw [← hy]
  simpa only [ContinuousLinearMap.zero_apply,zero_add] using
    (hasDerivAt_const s (project ι)).clm_apply (hz.hasDerivAt (Icc_mem_nhds hs.1 hs.2))

/-- If the velocities agree throughout a nondegenerate closed interval,
the mixed inf-sup condition identifies their pressures at all tested times,
including endpoints with only a one-sided momentum equation. -/
theorem MixedEvolutionOn.pressure_eq (m : MixedEvolutionOn E D x T S f p)
    (b : MixedEvolution E D x g q) (stable : Stable E A) (hT : 0 < T)
    (hS : S ⊆ Icc 0 T) (he : EqOn f g (Icc 0 T)) : EqOn p q S := by
  intro s hs
  obtain ⟨z,hz,hm⟩ := m.momentum s hs
  obtain ⟨w,hw,hb⟩ := b.momentum s
  have hw' : HasDerivWithinAt f w (Icc 0 T) s :=
    hw.hasDerivWithinAt.congr_of_mem (fun _ ht => he ht) (hS hs)
  rw [← hz.derivWithin (uniqueDiffOn_Icc hT s (hS hs)),
    hw'.derivWithin (uniqueDiffOn_Icc hT s (hS hs)),he (hS hs)] at hm
  obtain ⟨v,hv,_,h⟩ := stable _ (E.pres.sub_mem (m.member s hs).2 (b.member s).2)
  rw [inner_sub_left,← hm _ hv,← hb _ hv,sub_self,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Restrict a global mixed solution to the tested times in a finite
interval. Values assigned outside the interval may be arbitrary. -/
theorem MixedEvolution.restrict_eq (b : MixedEvolution E D x g q)
    (hT : 0 < T) (hS : S ⊆ Icc 0 T) (he : EqOn f g (Icc 0 T)) (hp : EqOn p q S) :
    MixedEvolutionOn E D x T S f p := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun s =>
    (b.momentum s).choose_spec.1.continuousAt
  refine ⟨(he (left_mem_Icc.mpr hT.le)).trans b.initial,hc.continuousOn.congr he,?_,?_,?_⟩
  · intro s hs
    rw [he (hS hs),hp hs]
    exact b.member s
  · intro s hs
    rw [he (hS hs)]
    exact b.constraint s
  intro s hs
  obtain ⟨z,hz,hm⟩ := b.momentum s
  refine ⟨z,hz.hasDerivWithinAt.congr_of_mem (fun _ ht => he ht) (hS hs),?_⟩
  rw [he (hS hs),hp hs]
  exact hm

end FEM

namespace Domain
open FEM Paper
variable {Ω : Polygon} {A r T : ℝ} {e : Element} {l : Level Ω A e}
    {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}

/-- Finite-interval characterization of the projected and mixed solutions
at level `l` with initial datum `x`. Velocities are unique up to and including
`T`. The pressure is unique precisely where the mixed equations are imposed. -/
structure Level.IntervalAgreement (l : Level Ω A e) (x : Velocity Ω) (T : ℝ) : Prop where
  /-- All projected solutions on the interval are restrictions of the global path. -/
  projected : ∀ (w : MixedPath l x) (u : ℝ → l.space.mass),
    FlowOn l.space.identify l.convection (l.projectTo x) T u ↔ EqOn u w.velocity (Icc 0 T)
  /-- The same assertion for ambient velocities and zero-mean pressures,
  allowing either endpoint to be included in the tested times. -/
  mixed : ∀ (w : MixedPath l x) (S : Set ℝ), Ioo 0 T ⊆ S → S ⊆ Icc 0 T →
    ∀ (f : ℝ → Velocity Ω) (p : ℝ → Scalar Ω),
    MixedEvolutionOn l.space.pair l.flux x T S f p ↔
      EqOn f (fun s => (w.velocity s : Velocity Ω)) (Icc 0 T) ∧ EqOn p w.pressure S

/-- Every analyzed level has unique finite-interval solutions in both
formulations, as witnessed by restriction of its global mixed path. -/
theorem Level.Analysis.interval_agreement (m : l.Analysis K r) (hT : 0 < T) :
    l.IntervalAgreement x T := by
  refine ⟨fun w _ => w.flow.interval_iff hT,?_⟩
  intro w S ho hc f p
  constructor
  · intro hf
    obtain ⟨proj,embed⟩ := hf.projected ho l.scheme
    have eq := (w.flow.interval_iff hT).mp proj
    have he : EqOn f (fun s => (w.velocity s : Velocity Ω)) (Ioo 0 T) := by
      intro s hs
      exact (embed s (ho hs)).symm.trans
        (congrArg l.space.mass.subtypeₗᵢ (eq (Ioo_subset_Icc_self hs)))
    have cont := l.space.mass.subtypeₗᵢ.continuous.comp w.flow.cont
    have full := he.of_subset_closure hf.cont cont.continuousOn Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne])
    exact ⟨full,hf.pressure_eq w.equations m.mesh.mixed.stable hT hc full⟩
  · rintro ⟨he,hp⟩
    exact w.equations.restrict_eq hT hc he hp

end Domain
end CNSAV
