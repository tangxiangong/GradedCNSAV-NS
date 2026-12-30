import CNSAV.ProjectedTest

/-! Smooth approximation with a modulus fixed before choosing a mesh.
The only data dependence is through the fixed mass datum and the
chosen compactly supported test at each prescribed tolerance. -/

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

/-- Select a single admissible smooth test, independently of all
discrete spaces. For inadmissible tolerances the value is immaterial. -/
noncomputable def fixedTest (P : W →L[ℝ] W) (tests : Submodule ℝ W) (x : W) (ρ : ℝ) : W := by
  classical
  exact if hf : ∃ z ∈ tests, P z=z ∧ ‖x-z‖ ≤ ρ then hf.choose else 0

/-- The selection meets all three requirements when the datum is
solenoidal and the tolerance strictly positive. -/
theorem fixedTest_spec {x : W} {ρ : ℝ} (hd : TestDense P tests) (hx : P x=x) (hρ : 0 < ρ) :
    fixedTest P tests x ρ ∈ tests ∧ P (fixedTest P tests x ρ)=fixedTest P tests x ρ ∧
    ‖x-fixedTest P tests x ρ‖ ≤ ρ := by
  have hh := hd x hx ρ hρ
  rw [fixedTest,dif_pos hh]
  exact hh.choose_spec

/-- A single coefficient for all bounds on the projection of one
fixed smooth solenoidal velocity. The constant C is the common
coefficient of the time argument. -/
noncomputable def testSize (X : Fields W) (A C r : ℝ) (z : W) :=
  let a := imageCost A*X.hess z
  let b := (1+projectionCost A)*X.grad z
  max a (max (Real.sqrt (C*‖z‖*a)) (max (Real.sqrt (C*(b^2)^(1-r)*(a^2)^r))
    (testGradient X A z)))

/-- A modulus with no finite-dimensional space or numerical mesh
among its arguments. -/
noncomputable def modulus (X : Fields W) (P : W →L[ℝ] W) (tests : Submodule ℝ W)
    (A r b : ℝ) (x : W) (ρ : ℝ) :=
  testSize X A (meshCost r A b) r (fixedTest P tests x ρ)


variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]

variable (m : MeshAnalysis E Y O K D L mesh e S B r)
    (p : PolygonAnalysis F O S maps rad tests r A)
    (g : Galerkin X P D ι J G Z) (pa : PotentialApprox E O h A)
variable (j : TestInterpolation X L mesh tests) (green : Green F A)
    {z x : W} {ρ : ℝ}
include m p g pa j green

/-- Projection of the chosen smooth comparison, including the
nonlinear test for two arbitrary discrete arguments. -/
theorem MeshAnalysis.smooth (hz : z ∈ tests) (hs : P z=z) (ha : ‖x-z‖ ≤ ρ) :
    SmoothTest J G Z (Scale.fractional J 1 r) (project ι x) (project ι z) ρ
      (testSize X A (meshCost r A rad.b) r z) := by
  let C := meshCost r A rad.b
  have sp := m.fractional p g pa
  have hc : 0 ≤ C := zero_le_one.trans sp.one
  have hv := p.regular hz
  have hi := projection_image m.elliptic m.mixed green hv hs
  have ht := projection_stable m.elliptic m.mixed (X.regular hv) hs
  have h₁ := (norm_nonneg _).trans hi
  have h₂ := (norm_nonneg _).trans ht
  have hr := m.normsOnDomain.exponent
  have hl := sub_nonneg.mpr hr.2.le
  have hh := hr.1.le
  have hw := sp.interpolate (project ι z)
  rw [show 2-(1+r)=1-r by ring,show 1+r-1=r by ring] at hw
  have h₃ := sp.agmon (project ι z)
  have h₄ := project_mass ι z
  change _ ≤ C*_ * _ at h₃ hw
  unfold testSize
  refine ⟨?_,hi.trans (le_max_left _ _),?_,?_,?_⟩
  · rw [← map_sub]
    exact (project_mass ι _).trans ha
  · apply le_max_of_le_right
    apply le_max_of_le_left
    exact Real.le_sqrt_of_sq_le (h₃.trans (by gcongr))
  · apply le_max_of_le_right
    apply le_max_of_le_right
    apply le_max_of_le_left
    exact Real.le_sqrt_of_sq_le (hw.trans (by gcongr))
  · intro v w
    exact (m.test_pair p g j hz hs v w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) (norm_nonneg _))
        (norm_nonneg _))

/-- Construction of the approximation input of the initial-window
bootstrap using the same tolerance function for every mesh. -/
theorem MeshAnalysis.approximable (hx : P x=x) :
    Approximable J G Z (Scale.fractional J 1 r) (project ι x)
      (modulus X P tests A r rad.b x) := by
  have hd := test_density p.dilations p.convolution p.support p.regular m.elliptic.one
  intro ρ hρ
  obtain ⟨hz,hs,ha⟩ := fixedTest_spec hd hx hρ
  exact ⟨_,m.smooth p g pa j green hz hs ha⟩

end CNSAV.FEM
