import CNSAV.InballLower

/-! A usual inradius and quasi-uniformity condition supplies all affine shape hypotheses with a mesh-independent constant. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
variable {Ω : Polygon} {T : Triangle} {n : ℕ} {h A κ r s : ℝ} {x y z : Plane}

/-- A physical inradius lower bound relative to the diameter and a
quasi-uniformity bound relative to the largest element. The witness
may be any inscribed radius. -/
def Triangle.Regular (T : Triangle) (h κ : ℝ) :=
  h ≤ κ*diam T.cell ∧ ∃ r : ℝ, 0 < r ∧ T.Inball r ∧ diam T.cell ≤ κ*r

/-- Uniform affine bound obtained from the geometric regularity constant.
It depends only on κ and the fixed unit simplex. -/
noncomputable def affineBound (κ : ℝ) := 2+2*κ^2*diam reference

/-- The uniform affine bound is admissible, including for the
element and Sobolev estimates that require a bound of at least one. -/
theorem affineBound_two (κ : ℝ) : 2 ≤ affineBound κ :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) diam_nonneg)

/-- Apply the two diameter comparisons just once, before any
derivative or change of variables is estimated. -/
theorem Triangle.Regular.common (p : T.Regular h κ) (hk : 1 ≤ κ) :
    T.Inball (h/κ^2) := by
  obtain ⟨r,_,⟨z,hz⟩,he⟩ := p.2
  have hp := zero_lt_one.trans_le hk
  refine ⟨z,(ball_subset_ball ?_).trans hz⟩
  rw [div_le_iff₀ (by positivity),sq,mul_comm r,mul_assoc]
  exact p.1.trans (mul_le_mul_of_nonneg_left he hp.le)

/-- Derive both metric bounds and the absolute determinant bound
using only the maximum diameter and the physical ball condition. -/
theorem Triangle.Regular.shape (p : T.Regular h κ) (hk : 1 ≤ κ)
    (hp : 0 < h) (hd : diam T.cell ≤ h) : T.Shape h (affineBound κ) := by
  have hκ := zero_lt_one.trans_le hk
  have he := affineBound_two κ
  have ha : 1 ≤ affineBound κ := by linarith
  refine ⟨hp,ha,?_,?_,(jac_upper hd).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))⟩
  · intro x y
    have hu := (p.common hk).lower (by positivity) (x-y)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
    rw [Triangle.map,Triangle.map,add_sub_add_right_eq_sub,← map_sub,
      div_mul_eq_mul_div,div_le_iff₀ (zero_lt_one.trans_le ha),affineBound]
    linarith only [hu,norm_nonneg (T.frame (x-y))]
  intro x y
  rw [Triangle.map,Triangle.map,add_sub_add_right_eq_sub,← map_sub]
  exact (frame_upper hd _).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hp.le) (norm_nonneg _))

end CNSAV.FEM
