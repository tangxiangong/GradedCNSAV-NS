import CNSAV.SpatialAssembly

/-! The convergence theorem at given mixed spaces, with the
reference, solution, all projected product estimates and all uniform
comparison hypotheses constructed from upstream results. -/

namespace CNSAV.Paper
open Spatial FEM Partition
open scoped RealInnerProductSpace

variable {W M Q H V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Fields W} {K P : W →L[ℝ] W} {J : H ≃L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
    {C A h : ℝ}
open Set MeasureTheory Filter Scale LocalLoad
variable {Ω : Polygon} {n k : ℕ} {mesh : Triangulation Ω n h A}
    {F : Forms X P M Q} {E : Pair F J ι} {Y : Pressures Q} {D : W →L[ℝ] W}
variable {e : Element} {L : Coordinates W Q} {u v w : W}
variable {S : Sobolev W} {r : ℝ} {B : W → ℝ}
variable {O : ScalarOps W Q} {G : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {rad : Radii Ω} {maps : PlaneMaps R W M} {tests : Submodule ℝ W}
variable {ε T H₂ τ α A₀ d : ℝ} {N : ℕ} {t : ℕ → ℝ}
    {x : W} {u : ℝ → W} {w : ℝ → V} {U O₁ : ℕ → V} {q : ℕ → ℝ}

/-- The time threshold and coefficients fixed by the domain,
datum, common family constants and the grading law. -/
noncomputable def rateChoice (grid : Partition N t τ α A₀ T) (hd : 0 < d)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) (X : Fields W) (P : W →L[ℝ] W)
    (tests : Submodule ℝ W) (A b : ℝ) (x : W) : TimeChoice :=
  timeChoice grid.grading.grid (1/T) (modulus X P tests A r b x) (meshCost_one r A b)
    (sq_nonneg ‖x‖) (show 1 < 1+r by linarith [hr.1]) hd

/-- The choice does not depend on how many nodes were taken
or on their positions. Its definition contains no discrete space. -/
theorem rateChoice_eq {n' : ℕ} {s : ℕ → ℝ} {σ : ℝ}
    (grid : Partition N t τ α A₀ T) (grid' : Partition n' s σ α A₀ T) (hd : 0 < d)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) (X : Fields W) (P : W →L[ℝ] W)
    (tests : Submodule ℝ W) (A b : ℝ) (x : W) :
    rateChoice grid hd hr X P tests A b x=rateChoice grid' hd hr X P tests A b x :=
  grid.timeChoice_eq grid' _ _ _ _ _ _



variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]
variable (m : MeshAnalysis E Y O K D L mesh e S B r)
    (p : PolygonAnalysis F O S maps rad tests r A)
    (g : Galerkin X P D ι J G Z) (pa : PotentialApprox E O h A)
    (j : TestInterpolation X L mesh tests) (green : Green F A)
    (grid : Partition N t τ α A₀ T) (hd : 0 < d) (hdT : d < T)
    (f : Exact X K P x T H₂ u) (a : FieldEstimates X P ε C) (h₂ : 0 < H₂)
    (he : 0 < ε) (he' : ε < 1/2)
include m p g pa j green grid hd hdT f a h₂ he he'

/-- All rates for the prescribed solution on the original graded
grid. The total mass error is a conclusion. No evolution error,
spatial or temporal, occurs in the list of hypotheses. -/
theorem total_error (flow : Flow J G (project ι x) w)
    (sol : WeightedTrajectory (N+2) (cutoff N t d) t 1 (1/T) (project ι x) J G U O₁ q) :
    let c := rateChoice grid hd m.exponent X P tests A rad.b x
    τ ≤ c.step → Rates J ι N (cutoff N t d) t (1/T) U q w u h ε c.rates
      (errorCost f a h₂ he tests A r rad.b) := by
  obtain ⟨hl,hc⟩ := stationaryCost_bounds A C
  exact combined_rates grid hd hdT f (spatial_fields a) h₂ he he' m.mixed.pos
    (m.elliptic.continuous hl) g.flux g.toRealization (m.fractional p g pa)
    (m.discrete_poincare rad.b) (stationary_norm m.elliptic m.mixed hc)
    (m.rt_second C) (m.approximable p g pa j green f.datum) flow sol

omit g in
/-- Existence version, constructing the actual mass-projected
bilinear map and both trajectories at every step size. The common
threshold is required for the estimates alone. -/
theorem physical_solution :
    let c := rateChoice grid hd m.exponent X P tests A rad.b x
    ∃ G Z w U O₁ q, Galerkin X P D ι J G Z ∧ Flow J G (project ι x) w ∧
      WeightedTrajectory (N+2) (cutoff N t d) t 1 (1/T) (project ι x) J G U O₁ q ∧
      (τ ≤ c.step → Rates J ι N (cutoff N t d) t (1/T) U q w u h ε c.rates
        (errorCost f a h₂ he tests A r rad.b)) := by
  obtain ⟨G,Z,g⟩ := m.spaces.galerkin m.polynomial m.projection m.norms m.adv
  have skew := g.toRealization.skew g.flux a
  obtain ⟨w,flow,_⟩ := Flow.exists_unique J G skew (project ι x)
  obtain ⟨U,O₁,q,sol⟩ := grid.trajectory J G skew (project ι x) hdT
  exact ⟨G,Z,w,U,O₁,q,g,flow,sol,
    total_error m p g pa j green grid hd hdT f a h₂ he he' flow sol⟩

end CNSAV.Paper
