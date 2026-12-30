import CNSAV.FiniteInterpolation

/-! The two gradient columns give a finite exponent estimate on the full weak gradient. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
open Scale
variable {t P : ℝ}

/-- Every first norm of a directional derivative is bounded by the
actual sum norm at order two. -/
theorem derivative_first (j : Fin 2) (u : Velocity Ω) :
    firstNorm (derivative Ω j u) ≤ strongNorm u := by
  have hd := derivative_bound j u
  unfold strongNorm firstNorm
  fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one] at hd ⊢ <;>
    linarith [norm_nonneg u,norm_nonneg (grad Ω (derivative Ω 0 u)),
      norm_nonneg (grad Ω (derivative Ω 1 u))]

/-- Both columns separately belong to the critical space. Reassembling
them yields the physical gradient estimate with complementary powers. -/
theorem OrdinaryInterpolation.gradient (a : OrdinaryInterpolation Ω (1-t) C)
    (hc : 0 ≤ C) (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ strong Ω) :
    grad Ω u ∈ finiteAt Ω Tensor t ∧
      normAt t (grad Ω u) ≤ (2*interpolationCost (1-t) C)*(strongNorm u)^(1-t)*‖grad Ω u‖^t := by
  have hr : 1-t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have ha (j) := a.finite_bound hc hr (strong_derivative hu j)
  obtain ⟨hh,he⟩ := columns_finite a hr.1 (fun j => (ha j).1)
  rw [sub_sub_cancel] at hh he
  have h (j) : normAt t (derivative Ω j u) ≤
      interpolationCost (1-t) C*‖grad Ω u‖^t*(strongNorm u)^(1-t) := by
    have hz := (ha j).2.2
    rw [sub_sub_cancel] at hz
    have hc' : 0 ≤ interpolationCost (1-t) C := by unfold interpolationCost; positivity
    exact hz.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (derivative_bound j u) ht.1.le) hc')
      (Real.rpow_le_rpow ((firstClass Ω).nonneg _) (derivative_first j u) hr.1.le)
      (Real.rpow_nonneg ((firstClass Ω).nonneg _) _) (by positivity))
  exact ⟨hh,he.trans ((add_le_add (h 0) (h 1)).trans_eq (by ring))⟩

end CNSAV.Domain
