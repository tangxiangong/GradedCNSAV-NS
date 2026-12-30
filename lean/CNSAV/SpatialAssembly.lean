import CNSAV.ApproximationModulus
import CNSAV.Combined

/-! Assembly of the spatial comparison with uniform constants for
either mixed element. The ordinary inequalities at exponent ε enter
only the spatial coefficient. -/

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
open Set MeasureTheory Filter Scale Paper LocalLoad
variable {Ω : Polygon} {n k : ℕ} {mesh : Triangulation Ω n h A}
    {F : Forms X P M Q} {E : Pair F J ι} {Y : Pressures Q} {D : W →L[ℝ] W}
variable {e : Element} {L : Coordinates W Q} {u v w : W}
variable {S : Sobolev W} {r : ℝ} {B : W → ℝ}
variable {O : ScalarOps W Q} {G : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {rad : Radii Ω} {maps : PlaneMaps R W M} {tests : Submodule ℝ W}
variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]

variable (m : MeshAnalysis E Y O K D L mesh e S B r)
    (p : PolygonAnalysis F O S maps rad tests r A)
    (g : Galerkin X P D ι J G Z) (pa : PotentialApprox E O h A)
variable (j : TestInterpolation X L mesh tests) (green : Green F A)
    {z x : W} {ρ : ℝ}

omit [CompleteSpace W] in
/-- Enlarge the constant of the ordinary continuous inequalities. -/
theorem enlarge_fields {ε c : ℝ} (f : FieldEstimates X P ε C) (h : C ≤ c) :
    FieldEstimates X P ε c where
  one := f.one.trans h
  interpolate := f.interpolate
  velocity z hz := by
    have := X.grad_nonneg z
    exact (f.velocity _ hz).trans (by gcongr)
  gradient z hz := by
    have := X.grad_nonneg z
    have := X.hess_nonneg z
    exact (f.gradient _ hz).trans (by gcongr)
  agmon z hz := by
    have := X.hess_nonneg z
    exact (f.agmon _ hz).trans (by gcongr)
  first z hz := by
    have := X.hess_nonneg z
    exact (f.first _ hz).trans (by gcongr)
  test := f.test
  left := f.left
  right := f.right
  skew := f.skew

/-- Common upper bound for the ordinary inequalities at the loss
exponent, continuous Stokes regularity and stationary approximation. -/
noncomputable def stationaryCost (A C : ℝ) := max C (max A (ritzCost A*A))

omit [CompleteSpace W] in
/-- The larger spatial coefficient is usable in all ordinary inequalities. -/
theorem spatial_fields {ε : ℝ} (f : FieldEstimates X P ε C) :
    FieldEstimates X P ε (stationaryCost A C) := enlarge_fields f (le_max_left _ _)

/-- The larger coefficient dominates both projection errors. -/
theorem stationaryCost_bounds (A C : ℝ) :
    A ≤ stationaryCost A C ∧ ritzCost A*A ≤ stationaryCost A C :=
  max_le_iff.mp (le_max_right _ _)

include m
omit [CompleteSpace W] [CompleteSpace Q] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] in
/-- Uniform RT approximation of arbitrary strong solenoidal fields. -/
theorem MeshAnalysis.rt_second (C : ℝ) (v : W) (hv : v ∈ X.reg) (hs : P v=v) :
    ‖v-D v‖ ≤ stationaryCost A C*h^2*X.hess v := by
  have := X.hess_nonneg v
  have := (stationaryCost_bounds A C).1
  exact (m.projection.approx m.tests m.interpolant hv hs).2.trans (by gcongr)

omit [CompleteSpace W] [CompleteSpace Q] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] in
/-- Uniform Poincaré inequality with the coefficient used in the
time argument, before choosing any spatial loss exponent. -/
theorem MeshAnalysis.discrete_poincare (b : ℝ) (v : V) :
    ‖v‖ ≤ meshCost r A b*‖J.symm v‖ :=
  (m.poincare v).trans (mul_le_mul_of_nonneg_right (meshCost_lower _ _ _) (norm_nonneg _))

variable {ε T H₂ : ℝ} {u : ℝ → W} {w : ℝ → V}
    (f : Exact X K P x T H₂ u) (a : FieldEstimates X P ε C) (h₂ : 0 < H₂)
    (he : 0 < ε) (he' : ε < 1/2)

/-- Spatial constant evaluated using only the fixed continuum, the
common family constants, the datum and its smooth comparison modulus. -/
noncomputable def errorCost (f : Exact X K P x T H₂ u) (a : FieldEstimates X P ε C)
    (h₂ : 0 < H₂) (he : 0 < ε) (tests : Submodule ℝ W) (A r b : ℝ) :=
  f.spaceConstant (spatial_fields (A := A) a) h₂ he (meshCost r A b) (modulus X P tests A r b x)

include p g pa j green f a h₂ he he'

/-- Nonlinear spatial comparison for a true Galerkin flow. Its
hypotheses contain no time grid, trajectory error or spatial error. -/
theorem MeshAnalysis.spatial (flow : Flow J G (project ι x) w)
    {s : ℝ} (hs : s ∈ Ioc 0 T) :
    ‖u s-ι (w s)‖ ≤ errorCost f a h₂ he tests A r rad.b*h^(2-2*ε)*s^(-1+ε) := by
  have sp := m.fractional p g pa
  obtain ⟨hl,hc⟩ := stationaryCost_bounds A C
  exact spatial_rate f (spatial_fields a) h₂ he (m.elliptic.continuous hl)
    g.toRealization sp.toVelocityEstimates flow g.flux he' m.mixed.pos
    (stationary_norm m.elliptic m.mixed hc) (m.rt_second C)
    (m.approximable p g pa j green f.datum) hs

end CNSAV.FEM
