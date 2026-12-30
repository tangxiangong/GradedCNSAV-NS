import CNSAV.GradientImage
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Recovery of a unique Lagrange multiplier from an inf-sup estimate on the continuous Hilbert spaces. -/

namespace CNSAV.Domain
open Spatial MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Stationary
variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T t s δ : ℝ} {n : ℕ}
variable {X : Submodule ℝ H} {G : H →ₗ[ℝ] V} {C : ℝ}

variable {D : V →L[ℝ] H} (hp : 0 < C)
    (h : ∀ p : H, ∃ v : V, ‖v‖ ≤ C*‖p‖ ∧ ‖p‖^2 ≤ ⟪D v,p⟫)

include h in
/-- The continuous divergence test gives the adjoint lower bound. -/
theorem lower (p : H) : ‖p‖ ≤ C*‖D.adjoint p‖ := by
  by_cases hz : p=0
  · simp [hz]
  obtain ⟨v,hv,he⟩ := h p
  rw [← D.adjoint_inner_right] at he
  have hh := he.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  linarith only [hh]

include hp h in
/-- A functional vanishing on the divergence kernel is pressure
work for a unique pressure. Closedness follows from the lower
bound and completeness of the mean-zero pressure space. -/
theorem multiplier (y : V) (hy : ∀ v : V, D v=0 → ⟪y,v⟫=0) :
    ∃! p : H, ∀ v : V, ⟪y,v⟫=⟪p,D v⟫ := by
  have hl := D.adjoint.antilipschitz_of_bound (K := ⟨C,hp.le⟩) (lower h)
  have hc : IsClosed (LinearMap.range D.adjoint : Set V) :=
    hl.isClosed_range D.adjoint.uniformContinuous
  have hn : y ∈ (LinearMap.ker D)ᗮ := by
    rw [Submodule.mem_orthogonal']
    exact hy
  rw [D.orthogonal_ker,hc.submodule_topologicalClosure_eq] at hn
  obtain ⟨p,hp⟩ := hn
  have he : D.adjoint p=y := hp
  refine ⟨p,fun v => by rw [← he,D.adjoint_inner_left],?_⟩
  intro r hr
  apply hl.injective
  rw [he]
  apply ext_inner_right ℝ
  intro v
  rw [D.adjoint_inner_left,hr]

end Stationary

end CNSAV.Domain
