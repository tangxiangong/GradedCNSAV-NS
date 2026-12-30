import CNSAV.EnergyInterval

/-! An elementary zero-error criterion with a continuous cumulative coefficient. Only short intervals in physical time enter the argument. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
namespace Energy

/-- A homogeneous integral inequality forces a continuous nonnegative
error to vanish. Only continuity of the primitive, including at zero,
is used to select a finite number of intervals. -/
theorem zero_error {e b : ℝ → ℝ} (h : ContinuousOn e (Icc 0 T))
    (hb : ContinuousOn b (Icc 0 T)) (h₀ : e 0=0) (hn : ∀ t, 0 ≤ e t)
    (he : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ M, (∀ r ∈ Icc s t, e r ≤ M) →
      e t-e s ≤ (b s-b t)*M) {t : ℝ} (ht : t ∈ Icc 0 T) : e t=0 := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hb) _ zero_lt_one
  have step {s t} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hd : t-s < δ)
      (hz : e s=0) : e t=0 := by
    obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst)
      (h.mono (Icc_subset_Icc hs ht))
    have hc := hu s ⟨hs,hst.trans ht⟩ r ⟨hs.trans hr.1,hr.2.trans ht⟩ (by
      rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hr.1)]
      linarith only [hr.2,hd])
    rw [Real.dist_eq] at hc
    have hl := he s r hs hr.1 (hr.2.trans ht) (e r)
      (fun _ hx => hm (Icc_subset_Icc_right hr.2 hx))
    have hm' : e t ≤ e r := hm (right_mem_Icc.mpr hst)
    apply le_antisymm _ (hn t)
    by_contra! hp
    have he' := mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt hc) (hp.trans_le hm')
    linarith only [hl,hz,he']
  have all (n : ℕ) : ∀ t ∈ Icc (0:ℝ) T, t ≤ n*(δ/2) → e t=0 := by
    induction n with
    | zero =>
      intro t ht hu
      rw [Nat.cast_zero,zero_mul] at hu
      rwa [le_antisymm hu ht.1]
    | succ n ih =>
      intro t ht hu
      rcases le_total t (n*(δ/2)) with h'|h'
      · exact ih t ht h'
      have hp : 0 ≤ (n:ℝ)*(δ/2) := by positivity
      rw [Nat.cast_succ,add_mul,one_mul] at hu
      exact step hp h' ht.2 (by linarith only [hu,hδ])
        (ih _ ⟨hp,h'.trans ht.2⟩ le_rfl)
  obtain ⟨n,hn⟩ := exists_nat_gt (t/(δ/2))
  exact all n t ht ((div_lt_iff₀ (by positivity : 0 < δ/2)).mp hn).le

end Energy

end CNSAV.Domain
