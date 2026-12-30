import CNSAV.Bessel

/-! Balance of the mass and homogeneous fractional derivative
under whole-plane dilation in two space dimensions. -/

namespace CNSAV.FEM
open Set Filter Scale Spatial
open scoped Topology

variable {R W M : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Ω : Polygon} {B : Radii Ω} {d A r : ℝ} {X : Fields W} {P : W →L[ℝ] W}
variable {D : PlaneMaps R W M} {Z : Submodule ℝ W}
variable {T U : ClassNorm R} {S : Sobolev W}
variable {N : Bessel R} {x y v : R} (p : PlaneNorms D N T U r A)
    (hr : r ∈ Ioo (0:ℝ) (1/2))

/-- The balancing length for two positive norms. The exponent
is chosen before scaling, independently of the mesh. -/
theorem balance_scale {m b : ℝ} (hm : 0 < m) (hb : 0 < b) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ d⁻¹*m+d^r*b=2*m^(1-1/(1+r))*b^(1/(1+r)) := by
  let q := 1/(1+r)
  let d := (m/b)^q
  have hd : 0 < d := by unfold d; positivity
  have h₁ : d^(1+r)=m/b := by
    unfold d q
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel (by positivity : 1+r ≠ 0),Real.rpow_one]
  have h₂ : d^r*b=d⁻¹*m := by
    rw [Real.rpow_add hd,Real.rpow_one] at h₁
    rw [inv_mul_eq_div,eq_div_iff hd.ne']
    linarith only [(eq_div_iff hb.ne').mp h₁]
  refine ⟨d,hd,?_⟩
  rw [h₂,Real.rpow_sub hm,Real.rpow_one]
  unfold d q
  rw [Real.div_rpow hm.le hb.le]
  have h₃ := Real.rpow_pos_of_pos hm (1/(1+r))
  have h₄ := Real.rpow_pos_of_pos hb (1/(1+r))
  field_simp
  ring

include p hr

/-- Sharp multiplicative interpolation to the supremum norm. The
case of zero mass requires no choice of a positive length. -/
theorem PlaneNorms.balance (hv : v ∈ U.space) :
    N.lp 0 v ≤ 2*A*‖v‖^(1-1/(1+r))*U.size v^(1/(1+r)) := by
  have ha := p.one
  rcases (norm_nonneg v).eq_or_lt with h|h
  · have he := norm_eq_zero.mp h.symm
    have ht := p.sup hv
    rw [he,U.zero] at ht ⊢
    exact ht.trans (by rw [mul_zero]; positivity)
  obtain ⟨_,hm,hh⟩ := p.chain _ hv
  obtain ⟨d,hd,hb⟩ := balance_scale h (h.trans_le (hm.trans hh)) hr.1
  exact (p.scaled hv hd).trans_eq (by rw [hb]; ring)

end CNSAV.FEM
