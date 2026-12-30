import CNSAV.PressureAffine
import CNSAV.VariationalStokes

/-! The literal mixed inf-sup hypothesis and a normalized test for each discrete pressure. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {e : Element} {hs : strong Ω ≤ bounded Ω} {d : Representation (forms hs)}
    {p : Scalar Ω}
variable {β : ℝ}

/-- Quotients in the velocity supremum for a fixed scalar. The
test space precedes elimination of the discrete pressure. -/
def ratios (mesh : Triangulation Ω n h A) (e : Element) (q : Scalar Ω) : Set ℝ :=
  {t | ∃ v ∈ dir Ω, VelocityShape mesh e (rep v) ∧ v ≠ 0 ∧
    t=⟪divergence Ω v,q⟫/(‖grad Ω v‖*‖q‖)}

/-- Uniform discrete inf-sup condition of the manuscript, written
as the lower bound on the supremum for each nonzero pressure. -/
def InfSup (mesh : Triangulation Ω n h A) (e : Element) (β : ℝ) :=
  ∀ q, AffineScalar mesh q → q ∈ meanZero Ω → q ≠ 0 → β ≤ sSup (ratios mesh e q)

/-- Select a velocity with quotient above half the lower bound.
No existence of a maximizing vector is assumed. -/
theorem InfSup.witness (a : InfSup mesh e β) (hb : 0 < β)
    (hq : AffineScalar mesh q) (hm : q ∈ meanZero Ω) (hn : q ≠ 0) :
    ∃ v ∈ dir Ω, VelocityShape mesh e (rep v) ∧ v ≠ 0 ∧
      β/2 < ⟪q,divergence Ω v⟫/(‖grad Ω v‖*‖q‖) := by
  have h := a q hq hm hn
  have hi : (ratios mesh e q).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,Real.sSup_empty] at h
    exact hb.not_ge h
  obtain ⟨_,⟨v,hv,hp,hne,rfl⟩,he⟩ :=
    exists_lt_of_lt_csSup hi ((half_lt_self hb).trans_le h)
  rw [real_inner_comm] at he
  exact ⟨v,hv,hp,hne,he⟩

/-- Normalize the velocity by its gradient and transfer the
quotient bound to the mixed kernel representation. -/
theorem InfSup.stable (a : InfSup mesh e β) (hb : 0 < β) (ha : 2 ≤ A*β)
    (pc : Poincare Ω A) (s : Spaces d.pair (pressure Ω) (coords Ω) mesh e) :
    Stable d.pair A := by
  intro q hq
  by_cases hq₀ : q=0
  · exact ⟨0,d.pair.vel.zero_mem,by simp,by simp [hq₀]⟩
  obtain ⟨hp,hp'⟩ := (s.pressure _).mp hq
  obtain ⟨v,hv,ht,hn,he⟩ := a.witness hb ⟨hp.1,hp'⟩ hp.2 hq₀
  have hg : 0 < ‖grad Ω v‖ := by
    by_contra! h
    have h₁ := pc v hv
    rw [le_antisymm h (norm_nonneg _),mul_zero] at h₁
    exact hn (norm_le_zero_iff.mp h₁)
  have hm : 0 < ‖q‖ := norm_pos_iff.mpr hq₀
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left (zero_le_two.trans ha) hb
  refine ⟨‖grad Ω v‖⁻¹ • v,d.pair.vel.smul_mem _ ((s.velocity v).mpr ⟨hv,ht⟩),?_,?_⟩
  · change ‖grad Ω _‖ ≤ 1
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hg.ne']
  · rw [map_smul,real_inner_smul_right,← mul_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,
      le_div_iff₀ hg]
    change ‖q‖*‖grad Ω v‖ ≤ A*⟪q,divergence Ω v⟫
    rw [lt_div_iff₀ (mul_pos hg hm)] at he
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg hg.le hm.le),
      mul_le_mul_of_nonneg_left he.le hA]

end CNSAV.Domain
