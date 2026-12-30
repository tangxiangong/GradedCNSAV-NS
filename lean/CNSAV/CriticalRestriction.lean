import CNSAV.CriticalSeries

/-! Local representatives of the mass limit on each patch, without pointwise summability assumptions. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}

/-- The finite-depth truncation with the same background as the full series. -/
noncomputable def truncateAt (u : Velocity box) (k : ℕ) : Velocity box :=
  u+∑ n ∈ Finset.range k, term n

/-- Strong mass convergence of the truncations. -/
theorem truncate_limit (u : Velocity box) :
    Tendsto (truncateAt u) atTop (𝓝 (critical u)) :=
  tendsto_const_nhds.add term_summable.hasSum.tendsto_sum_nat

/-- Sufficiently small patches see no background. -/
def TailZero (u : Velocity box) :=
  ∀ᶠ n in atTop, rep u =ᵐ[volume.restrict (patchSet n)] (fun _ => 0)

/-- Zero extension commutes with finite sums up to a single null set. -/
theorem rep_finset (s : Finset ℕ) (v : ℕ → Velocity Ω) :
    rep (∑ n ∈ s, v n) =ᵐ[volume] (fun z => ∑ n ∈ s, rep (v n) z) := by
  induction s using Finset.induction_on with
  | empty => simpa using (rep_zero (Ω := Ω) (E := Plane))
  | @insert n s hn ih =>
    simp_rw [Finset.sum_insert hn]
    filter_upwards [rep_add (v n) (∑ i ∈ s, v i),ih] with x hx h
    rw [hx,Pi.add_apply,h]

/-- Once included, the local term is unchanged by every further
refinement of the cutoff. -/
theorem truncate_patch (h : n < k) (u : Velocity box) :
    rep (truncateAt u k) =ᵐ[volume.restrict (patchSet n)]
      (fun z => rep u z+amplitude n • curlBubble (patch n) z) := by
  have h₁ := ae_all_iff.mpr fun i => rep_smul (amplitude i) (packet i)
  have h₂ := ae_all_iff.mpr fun i => (packet_stream i).velocity
  have h₃ := (rep_add u (∑ i ∈ Finset.range k, term i)).trans
    (EventuallyEq.rfl.add (rep_finset (Finset.range k) term))
  filter_upwards [ae_restrict_of_ae h₁,ae_restrict_of_ae h₂,ae_restrict_of_ae h₃,
    ae_restrict_mem (show MeasurableSet (patchSet n) from isOpen_interior.measurableSet)]
    with z ha hb hc hz
  rw [truncateAt,hc,Pi.add_apply,Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr h)]
  · rw [term,ha n,Pi.smul_apply,hb n,indicator_of_mem hz]
  · intro m _ hm
    rw [term,ha m,Pi.smul_apply,hb m,indicator_of_notMem (disjoint_left.mp
      (patch_disjoint hm.symm) hz),smul_zero]

/-- Each packet is recovered from the L² limit on its own triangle. -/
theorem critical_patch (n : ℕ) (u : Velocity box) :
    rep (critical u) =ᵐ[volume.restrict (patchSet n)]
      (fun z => rep u z+amplitude n • curlBubble (patch n) z) := by
  have hl := ((spread box Plane).continuous.tendsto _).comp (truncate_limit u)
  obtain ⟨σ,hσ,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  have he (k) : ∀ᵐ z ∂volume.restrict (patchSet n), n < k →
      spread box Plane (truncateAt u k) z=rep u z+amplitude n • curlBubble (patch n) z := by
    by_cases h : n < k
    · exact (EventuallyEq.trans (ae_restrict_of_ae (spread_ae _))
        (truncate_patch h u)).mono (fun _ e _ => e)
    · exact Eventually.of_forall (fun _ hh => (h hh).elim)
  filter_upwards [ae_all_iff.mpr he,ae_restrict_of_ae hs,
    ae_restrict_of_ae (spread_ae (critical u))] with z hz ht hu
  rw [← hu]
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [hσ.tendsto_atTop.eventually (eventually_gt_atTop n)] with k hk
  exact (hz _ hk).symm

/-- Single-packet formula at all sufficiently fine depths. -/
theorem TailZero.restrict (hu : TailZero u) :
    ∀ᶠ n in atTop, critical u =ᵐ[volume.restrict (patchSet n)]
      (fun z => amplitude n • curlBubble (patch n) z) := by
  filter_upwards [hu] with n h
  have h₁ := ae_mono (show volume.restrict (patchSet n) ≤ area box from
    Measure.restrict_mono_set volume (patch_inside n)) (rep_ae (critical u))
  filter_upwards [h,critical_patch n u,h₁] with z hz he h'
  rw [← h',he,hz,zero_add]

end CNSAV.Experiment
