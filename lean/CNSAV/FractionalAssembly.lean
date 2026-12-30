import CNSAV.RTProduct
import CNSAV.DiscreteAgmon

/-! Assembly of the normalized fractional product, embeddings,
shifted-load and weak estimates from ordinary spaces and the mixed
element. The final coefficient contains neither h nor the time grid. -/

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

/-- Polygon data for the extension, Helmholtz and multiplication
arguments. All function spaces in this structure are independent
of the triangulation, the data, and the temporal discretization. -/
structure PolygonAnalysis (F : Forms X P M Q) (O : ScalarOps W Q) (S : Sobolev W)
    (maps : PlaneMaps R W M) (rad : Radii Ω) (tests : Submodule ℝ W)
    (r A : ℝ) : Prop where
  /-- Identities for whole-plane dilations. -/
  dilations : Dilations maps rad
  /-- Ordinary mollification with a smooth unit-mass kernel. -/
  convolution : Convolution maps X A
  /-- Support under extension, dilation and convolution. -/
  support : SupportRules maps rad P tests
  /-- Compactly supported smooth fields are strong Dirichlet fields. -/
  regular : tests ≤ X.reg
  /-- Poisson and potential theory of the polygon. -/
  stream : Stream F S O A
  /-- Bessel potential identities, extension and the smooth product theorem. -/
  harmonic : ∃ T U N Y, Extension maps S T r A ∧ Harmonic maps X S N Y T U r A

/-- A common bound for every spatial estimate in the temporal proof.
A contains the ordinary constants for fixed r and b is the fixed
outer radius. Neither depends on the spatial loss exponent. -/
noncomputable def meshCost (r A b : ℝ) :=
  max A (max (scaleCost r) (max (velocityCost r A) (max (jointCost r A)
    (max (productCost r A b) (max ((transportCost r A)^2) (shiftCost r A))))))

/-- The common bound dominates the Poincaré constant. -/
theorem meshCost_lower (r A b : ℝ) : A ≤ meshCost r A b := le_max_left _ _

/-- The common bound dominates one. -/
theorem meshCost_one (r A b : ℝ) : 1 ≤ meshCost r A b :=
  (show 1 ≤ scaleCost r from le_max_left _ _).trans
    ((le_max_left _ _).trans (le_max_right _ _))


variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]

variable (m : MeshAnalysis E Y O K D L mesh e S B r)
    (p : PolygonAnalysis F O S maps rad tests r A)
    (g : Galerkin X P D ι J G Z) (pa : PotentialApprox E O h A)
include m p

omit [CompleteSpace W] [CompleteSpace Q] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] in
/-- Derive both ordinary embeddings for the selected order from
the fixed-domain input, with no discrete hypotheses in their statements. -/
theorem MeshAnalysis.embeddings : DomainBounds X S r A := by
  obtain ⟨_,_,_,_,ext,a⟩ := p.harmonic
  exact a.coordinates.bounds m.normsOnDomain ext m.exponent a.plane

include pa g

/-- H^r stability of the mass projection is applied to the
unprojected RT load after both parts of the product are controlled. -/
theorem MeshAnalysis.product (v w : V) :
    ‖fractional J 0 r (G v w)‖ ≤
      productCost r A rad.b*(X.lp 0 (ι v)+‖J.symm v‖)*‖fractional J 1 r w‖ := by
  obtain ⟨_,_,_,_,ext,a⟩ := p.harmonic
  obtain ⟨hz,hb⟩ := m.raw g (m.embeddings p) (a.domain m.normsOnDomain ext m.exponent) v w
  have h := fractional_projection m.elliptic m.mixed m.normsOnDomain p.dilations
    p.convolution p.support p.regular ext m.exponent p.stream pa hz
  rw [g.load] at h
  exact (h.trans (mul_le_mul_of_nonneg_left hb (fractionalCost_nonneg rad m.elliptic.one))).trans_eq
    (by unfold productCost; ring)

/-- The complete spatial input for the time argument. No estimate
on a discrete trajectory or on a discrete convective product is
assumed. The energy interpolants are the normalized K integrals. -/
theorem MeshAnalysis.fractional : Fractional J G Z
    (Scale.fractional J 1 r) (Scale.fractional J 0 r) (1+r) (meshCost r A rad.b) := by
  let C := meshCost r A rad.b
  obtain ⟨_,hs,hv,hj,hp,ht,hl⟩ : A ≤ C ∧ scaleCost r ≤ C ∧ velocityCost r A ≤ C ∧
      jointCost r A ≤ C ∧ productCost r A rad.b ≤ C ∧ (transportCost r A)^2 ≤ C ∧
      shiftCost r A ≤ C := by
    simpa only [meshCost,max_le_iff] using (show meshCost r A rad.b ≤ C from le_rfl)
  have d := m.embeddings p
  have a := m.velocity g d hv
  refine { Scale.scale J m.exponent hs,a with
    embedding := ?_
    product := ?_
    transport := ?_
    resolvent := ?_ }
  · intro v
    exact (m.joint g d v).trans (by gcongr)
  · intro v w
    have he : X.lp 0 (ι v)+‖J.symm v‖ ≤ Z v := by
      rw [g.joint]
      exact add_le_add (le_add_of_nonneg_right (X.lp_nonneg _ _)) le_rfl
    have hn : 0 ≤ C := zero_le_one.trans (meshCost_one _ _ _)
    exact (m.product p g pa v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hp he (add_nonneg (X.lp_nonneg _ _) (norm_nonneg _)) hn) (norm_nonneg _))
  · intro v w
    rw [show 1+r-1=r by ring,show 2-(1+r)=1-r by ring]
    exact (m.transport g d v w).trans (by gcongr)
  · intro v w z c hc he
    exact (m.shifted g d v w z c hc he).trans (by gcongr)

end CNSAV.FEM
