import CNSAV.StripIntegral

/-! An exact cover by small and large annuli and summability at infinity. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace BoundaryStrip
variable {B : Radii Ω} {r t d s K : ℝ} {N i j : ℕ}
    {x y z : Plane}
variable {g : Plane → ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} {R : ℝ}

/-- The two lists of half-open annuli cover every strictly positive
distance, including the geometric breakpoints themselves. -/
theorem cover (B : Radii Ω) (hk : 1 < K) (hd : 0 < d) :
    ∃ j : ℕ, d ∈ Ico (B.a*length K j/K) (B.a*length K j) ∨
      d ∈ Ico (B.a*K^(j+1)/K) (B.a*K^(j+1)) := by
  have ha := B.pos
  have hp := zero_lt_one.trans hk
  rcases lt_or_ge (d/B.a) 1 with h|h
  · obtain ⟨n,hn,h₁⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < d/B.a) h.le
      (inv_pos.mpr hp) (inv_lt_one_of_one_lt₀ hk)
    have he (j) (hj : K⁻¹^(j+1) ≤ d/B.a) (hh : d/B.a < K⁻¹^j) :
        d ∈ Ico (B.a*length K j/K) (B.a*length K j) := by
      rw [pow_succ,le_div_iff₀ ha] at hj
      rw [div_lt_iff₀ ha] at hh
      exact ⟨le_trans (by unfold length; rw [div_eq_mul_inv]; exact le_of_eq (by ring)) hj,
        hh.trans_eq (mul_comm _ _)⟩
    rcases h₁.eq_or_lt with heq|hlt
    · cases n with
      | zero => rw [pow_zero] at heq; exact (h.ne heq).elim
      | succ n =>
        refine ⟨n,Or.inl (he n heq.ge ?_)⟩
        rw [heq,pow_succ]
        exact mul_lt_of_lt_one_right (by positivity) (inv_lt_one_of_one_lt₀ hk)
    · exact ⟨n,Or.inl (he n hn.le hlt)⟩
  · obtain ⟨n,hn,h₁⟩ := exists_nat_pow_near h hk
    refine ⟨n,Or.inr ⟨?_,(div_lt_iff₀ ha |>.mp h₁).trans_eq (mul_comm _ _)⟩⟩
    rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hp.ne',mul_comm]
    exact (le_div_iff₀ ha).mp hn

/-- Ratio of the tail estimate on large annuli. -/
noncomputable def tailRatio (K r : ℝ) := (K^(2*r))⁻¹

/-- Every positive order gives a summable far tail. -/
theorem tail_lt (hk : 1 < K) (hr : 0 < r) : tailRatio K r ∈ Ioo (0:ℝ) 1 :=
  ⟨inv_pos.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans hk) _),
    inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hk (by positivity))⟩

/-- At large distances the ordinary mass alone gives a summable
bound on the contributions of the strips. -/
theorem far_sum (B : Radii Ω) (hk : 1 < K) (hr : 0 < r)
    (hm : Integrable (fun x => ‖f x‖^2)) (n : ℕ) :
    ∑ j ∈ Finset.range n, weighted B r (K^(j+1)) f ≤
      massSq f*(1-tailRatio K r)⁻¹ := by
  have hp := zero_lt_one.trans hk
  have ht := tail_lt hk hr
  have h (j : ℕ) : weighted B r (K^(j+1)) f ≤ massSq f*tailRatio K r^j := by
    have he : (K^(j+1))^(2*r)=(K^(2*r))^(j+1) := by
      rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_mul_natCast hp.le,
        mul_comm ((↑(j+1:ℕ)):ℝ)]
    rw [weighted,div_eq_mul_inv,he,← inv_pow]
    exact mul_le_mul (mass_bound B _ hm) (pow_le_pow_of_le_one ht.1.le ht.2.le
      (Nat.le_succ j)) (by positivity) (massSq_nonneg _)
  refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
  rw [← Finset.mul_sum,← tsum_geometric_of_lt_one ht.1.le ht.2]
  exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one ht.1.le ht.2).sum_le_tsum _
    (fun _ _ => pow_nonneg ht.1.le _)) (massSq_nonneg _)

end BoundaryStrip

end CNSAV.Domain
