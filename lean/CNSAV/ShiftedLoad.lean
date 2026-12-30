import CNSAV.JointEmbedding

/-! The finite-exponent estimate and the shifted convection load
at upper fractional order. The latter uses the complementary order
1-r on the test, with no inverse power of the time step. -/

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
variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V] [CompleteSpace Q]

variable (m : MeshAnalysis E Y O K D L mesh e S B r)
    (g : Galerkin X P D ι J G Z) (d : DomainBounds X S r A)

/-- Coefficient for transport in L² before squaring. -/
noncomputable def transportCost (r A : ℝ) := rtGN r A*(2*A^2*embeddingCost r A)

/-- Coefficient after duality in the shifted equation. -/
noncomputable def shiftCost (r A : ℝ) :=
  Real.sqrt (normal r)*(2*A^2*embeddingCost r A)*(A^3*Real.sqrt (normal (1-r)))

include m
omit [CompleteSpace W] [CompleteSpace H] [CompleteSpace V] [CompleteSpace Q]
    [FiniteDimensional ℝ V] in
/-- The discrete gradient is in every required Lebesgue space,
even though the norm can depend on the mesh. -/
theorem MeshAnalysis.finiteGradient (w : V) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ι w ∈ X.gfinite t :=
  m.polynomial.gradients _ (E.conforming w) (m.spaces.cubic (E.member w)) _ ht

omit [CompleteSpace W] [CompleteSpace Q] in
/-- Discrete embedding at the complementary order 1-r. -/
theorem MeshAnalysis.complementary (v : V) :
    X.lp r (ι v) ≤ A^3*Real.sqrt (normal (1-r))*‖power J (1-r) v‖ := by
  obtain ⟨S',j⟩ := m.lowerSpace
  simpa only [sub_sub_cancel] using discrete_low j E v

include g d

/-- L² bound via Hölder with finite exponents, the projected
Gagliardo–Nirenberg inequality and the gradient embedding. -/
theorem MeshAnalysis.transport (v w : V) :
    ‖G v w‖^2 ≤ (transportCost r A)^2*(‖v‖^2)^r*(‖J.symm v‖^2)^(1-r)*
      ‖fractional J 1 r w‖^2 := by
  have hr := m.normsOnDomain.exponent
  have hv := m.toRTData.gn hr m.finite v
  change _ ≤ rtGN r A*‖v‖^r*‖J.symm v‖^(1-r) at hv
  have hw := m.gradient d w
  have hs : 1-r ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩
  have h := (project_mass ι _).trans (m.adv.finite _ hr _ (g.flux.bounded (ι v))
    _ (g.dir w) (m.finiteGradient w hs))
  rw [g.load] at h
  have hh := h.trans (mul_le_mul hv hw (X.gp_nonneg _ _) ((X.lp_nonneg _ _).trans hv))
  have he := pow_le_pow_left₀ (norm_nonneg _) hh 2
  simp only [mul_pow,← Real.rpow_mul_natCast (norm_nonneg _)] at he
  rw [← Real.rpow_natCast_mul (norm_nonneg _),← Real.rpow_natCast_mul (norm_nonneg _),
    mul_comm (↑(2:ℕ)) r,mul_comm (↑(2:ℕ)) (1-r)]
  exact he.trans_eq (by unfold transportCost; ring)

/-- The raw forcing has order r-1 in the power scale. This proof
places the mass norm on the advector without differentiating it. -/
theorem MeshAnalysis.dual_load (v w : V) :
    ‖power J (-(1-r)) (G v w)‖ ≤
      (2*A^2*embeddingCost r A)*(A^3*Real.sqrt (normal (1-r)))*‖v‖*
        ‖fractional J 1 r w‖ := by
  have ha := zero_lt_one.trans_le m.elliptic.one
  have hc := embeddingCost_nonneg ha r
  have hr := m.normsOnDomain.exponent
  have hs : 1-r ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩
  apply Scale.dual J (by positivity)
  intro z
  rw [← g.load,project_test]
  have ht := m.adv.dual _ hr _ (g.flux.bounded (ι v)) _ (g.dir w)
    (m.finiteGradient w hs) _ (g.bounded z)
  have h₁ := (g.flux.mass (ι v)).trans_eq (ι.norm_map _)
  have h₂ := mul_le_mul h₁ (m.gradient d w) (X.gp_nonneg _ _) (norm_nonneg _)
  exact (ht.trans (mul_le_mul h₂ (m.complementary z) (X.lp_nonneg _ _)
    (by positivity))).trans_eq (by ring)

/-- Positive real shifts of the original discrete Stokes operator.
The step factor in the right-hand side cancels uniformly. -/
theorem MeshAnalysis.shifted (v w z : V) (c : ℝ) (hc : 0 < c)
    (he : stokesShift J 1 c z=c • G v w) :
    ‖fractional J 1 r z‖ ≤ shiftCost r A*‖v‖*‖fractional J 1 r w‖ := by
  have ht := Scale.shifted J hc he (1+r)
  rw [show 2-(1+r)=1-r by ring] at ht
  rw [norm_fractional J 1 r z]
  exact (mul_le_mul_of_nonneg_left (ht.trans (m.dual_load g d v w))
    (Real.sqrt_nonneg _)).trans_eq (by unfold shiftCost; ring)

end CNSAV.FEM
