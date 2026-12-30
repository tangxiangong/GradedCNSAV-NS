import CNSAV.Continuum
import CNSAV.DiscreteSmall

/-! From the exact Navier–Stokes equation and the semidiscrete
initial value problem to the spatial error for any fixed end time.
Each time used in the comparison is selected independently of h. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t s T C h : ℝ}
open Paper

variable [CompleteSpace W] {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}

variable {X : Fields W} {ε A R b : ℝ} {D : W →L[ℝ] W} {x : W} {u : ℝ → W}
    {Z : Seminorm ℝ V} {Y : V →ₗ[ℝ] V} {m : ℝ → ℝ} {w : ℝ → V}

/-- Identification of the finite-dimensional spaces and their nonlinear
term with the corresponding fields in the ambient velocity space. -/
structure Realization (X : Fields W) (D : W →L[ℝ] W) (ι : V →ₗᵢ[ℝ] W) (J : H ≃L[ℝ] V)
    (B : V →L[ℝ] V →L[ℝ] V) (Z : Seminorm ℝ V) : Prop where
  /-- Conforming, no-slip discrete velocities. -/
  dir : ∀ v, ι v ∈ X.dir
  /-- Dirichlet norm of an embedded velocity. -/
  grad : ∀ v, X.grad (ι v)=‖J.symm v‖
  /-- Mass projection of the unprojected convection. -/
  load : ∀ v w, project ι (X.adv (D (ι v)) (ι w))=B v w
  /-- The projected supremum norm is included in Z. -/
  sup : ∀ v, X.lp 0 (D (ι v)) ≤ Z v

omit [CompleteSpace H] in
/-- Skew cancellation for a discrete velocity from the actual continuous
divergence-free and zero-normal-trace conditions on its RT projection. -/
theorem Realization.skew (a : Realization X D ι J B Z) (d : Flux X P D)
    (e : FieldEstimates X P ε C) (v w : V) : ⟪B v w,w⟫=0 := by
  rw [← a.load,project_test]
  linarith only [e.skew _ (d.bounded (ι v)) (d.solenoidal _) _ (a.dir w) _ (a.dir w)]

/-- Common bound for the individual solution norms, calculated before
comparing the solutions. M is the norm of the fixed ambient datum. -/
noncomputable def pairBound (C A M R : ℝ) :=
  max (max 1 M) (max R (max (Real.sqrt (4*C*M*R)) (A*Flow.pointCap 2 A (M^2))))

/-- Positivity of the common bound for individual solution norms. -/
theorem pairBound_pos (C A M R : ℝ) : 0 < pairBound C A M R :=
  zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))

/-- Squared mass bound for the projected datum with the unprojected
norm as budget. -/
theorem projected_budget (ι : V →ₗᵢ[ℝ] W) (x : W) : ‖project ι x‖^2 ≤ ‖x‖^2 :=
  pow_le_pow_left₀ (norm_nonneg _) (project_mass ι x) 2

variable (f : Exact X K P x T R u) (e : FieldEstimates X P ε C)
    (hR : 0 < R) (he : 0 < ε)

/-- Uniform time for the two weighted supremum norms. The choice uses the
continuous flow and the common approximation modulus, not the mesh. -/
noncomputable def Exact.splitTime (f : Exact X K P x T R u) (e : FieldEstimates X P ε C)
    (hR : 0 < R) (he : 0 < ε) (A : ℝ) (m : ℝ → ℝ) :=
  let M := pairBound C A ‖x‖ R
  min (f.smallTime e hR (supTolerance_spec he (pairBound_pos C A ‖x‖ R) C).1)
    (initialTime A (‖x‖^2) (supTolerance ε C M) m)

/-- The spatial error coefficient for the fixed domain, data, T and
uniform approximation constants. -/
noncomputable def Exact.spaceConstant (f : Exact X K P x T R u) (e : FieldEstimates X P ε C)
    (hR : 0 < R) (he : 0 < ε) (A : ℝ) (m : ℝ → ℝ) :=
  spaceCost (ε/2) (comparisonFactor ε C (pairBound C A ‖x‖ R)) (f.splitTime e hR he A m) T

variable (p : ContinuousStokes X K P C) (a : Realization X D ι J B Z)
    (sp : VelocityEstimates J B Z A) (g : Flow J B (project ι x) w)
include f e p a sp g

/-- All separate bounds used in the comparison, at any positive time. -/
theorem Exact.pairAt (ht : t ∈ Ioc 0 T) :
    PairAt X P D (pairBound C A ‖x‖ R) t (u t) (ι (w t)) := by
  let M := pairBound C A ‖x‖ R
  have hh : (1 ≤ M ∧ ‖x‖ ≤ M) ∧ R ≤ M ∧ Real.sqrt (4*C*‖x‖*R) ≤ M ∧
      A*Flow.pointCap 2 A (‖x‖^2) ≤ M := by
    simpa only [pairBound,max_le_iff] using (show pairBound C A ‖x‖ R ≤ M from le_rfl)
  have hz := sp.reference g (projected_budget ι x) ht.1
  have hw := hz.2.trans hh.2.2.2
  obtain ⟨hr,h₂⟩ := f.strong t ht
  refine ⟨hr,f.motion.range t ht,a.dir _,(f.mass e p.inverse ht).trans hh.1.2,
    ?_,h₂.trans hh.2.1,?_,(f.sup e p.inverse ht).trans hh.2.2.1,?_⟩
  · rw [ι.norm_map]
    exact (g.mass ht.1.le).trans ((project_mass ι x).trans hh.1.2)
  · rw [a.grad]
    exact (mul_le_mul_of_nonneg_left (sp.grad _) (Real.sqrt_nonneg _)).trans hw
  · exact (mul_le_mul_of_nonneg_left (a.sup _) (Real.sqrt_nonneg _)).trans hw

variable [FiniteDimensional ℝ V]
include hR he

/-- Spatial velocity error on the entire time interval. The separate
estimates and comparison trace are constructed from the equations. -/
theorem spatial_rate (d : Flux X P D)
    (he' : ε < 1/2) (hh : 0 < h) (stationary : ‖K-discrete J ι‖ ≤ C*h^2)
    (approx : ∀ v ∈ X.reg, P v=v → ‖v-D v‖ ≤ C*h^2*X.hess v)
    (app : Approximable J B Z Y (project ι x) m) (ht : t ∈ Ioc 0 T) :
    ‖u t-ι (w t)‖ ≤ f.spaceConstant e hR he A m*h^(2-2*ε)*t^(-1+ε) := by
  let M := pairBound C A ‖x‖ R
  have hm : 0 < M := pairBound_pos _ _ _ _
  have hδ := (supTolerance_spec he hm C).1
  have hc := f.smallTime_spec e hR hδ
  have hb : 0 < f.splitTime e hR he A m :=
    lt_min hc.1 (initialTime_pos sp.one hδ (‖x‖^2) m)
  have hx : ‖x‖ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have q := discrete_conforming J ι a.dir a.grad
  have hg := motion_of_flow (G := discreteLoad X D (ι ∘ w)) g (fun _ => a.load _ _) T
  apply spatial_comparison p q e d he he' hh stationary approx hx f.motion hg
    (fun _ hs => f.pairAt e p a sp g hs) hm hb _ ht
  intro s hs hsb
  obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hsb
  exact ⟨hc.2 s hs hs₁,(mul_le_mul_of_nonneg_left (a.sup _) (Real.sqrt_nonneg _)).trans
    (semidiscrete_small sp (projected_budget ι x) app g hδ hs.1 hs₂).1⟩

end CNSAV.Spatial
