import CNSAV.HatVelocity
import CNSAV.SmoothPiece
import CNSAV.FiniteShapes
import CNSAV.ReferenceExtension
import CNSAV.PositiveOrder
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Local fractional seminorms of the normalized packets in the critical datum.
For each order strictly between zero and one half the individual densities
are integrable. Their positive contributions on disjoint pairs of triangles
force divergence of the squared seminorm of the full velocity. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {r : ℝ} {n : ℕ}

private theorem patch_congr {v w : Plane → Plane}
    (he : v =ᵐ[volume.restrict (patchSet n)] w) (r : ℝ) :
    differences r v =ᵐ[volume.restrict (patchSet n ×ˢ patchSet n)] differences r w := by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with p hx hy
  exact congrArg₂ (fun x y : Plane => ‖x-y‖^2/‖p.1-p.2‖^(2+2*r)) hx hy

private theorem patch_polynomial (hr : r ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    IntegrableOn (differences r (fun z => amplitude n • curlBubble (patch n) z))
      (patchSet n ×ˢ patchSet n) := by
  let v := fun z => amplitude n • curlBubble (patch n) z
  have hv : ContDiff ℝ ∞ v := contDiff_const.smul (curl_degree (patch n)).smooth
  have b := smooth_piece (patch n) hv
  obtain ⟨_,ha⟩ := (Fan.shape (patch n) zero_lt_one).exists
  obtain ⟨_,h⟩ := reference_extension Plane hr
  have hi : Integrable (differences r ((patchSet n).indicator v)) :=
    (ha.pull hr.1 b.physical.measurable (h hr _ _ b.pulled).1).1
  have he : (patchSet n).indicator v =ᵐ[volume.restrict (patchSet n)] v :=
    indicator_ae_eq_restrict isOpen_interior.measurableSet
  exact hi.integrableOn.congr (patch_congr he r)

/-- For an order `r` strictly between zero and one half, the unnormalized
profile coefficient is positive independently of the full series. -/
theorem profileCost_pos (hr : r ∈ Ioo (0:ℝ) (1/2)) : 0 < profileCost r := by
  have h := variation_positive (U := patchSet 0) isOpen_interior
    (continuous_const.smul (curl_degree (patch 0)).smooth.continuous)
    (patch_distinct 0 (amplitude_pos 0)) (patch_polynomial hr 0)
  rw [patch_scaling,div_pos_iff_of_pos_right (Real.rpow_pos_of_pos (pitch_pos _) _)] at h
  exact pos_of_mul_pos_left h (sq_nonneg _)

private theorem term_patch (n : ℕ) :
    term n =ᵐ[volume.restrict (patchSet n)] (fun z => amplitude n • curlBubble (patch n) z) := by
  have h := ae_mono (show volume.restrict (patchSet n) ≤ area box from
    Measure.restrict_mono_set volume (patch_inside n)) (rep_ae (term n))
  filter_upwards [h,ae_restrict_of_ae (rep_smul (amplitude n) (packet n)),
    ae_restrict_of_ae (packet_stream n).velocity,
    ae_restrict_mem (show MeasurableSet (patchSet n) from isOpen_interior.measurableSet)]
    with z hz he hv hm
  rw [← hz,term,he,Pi.smul_apply,hv,indicator_of_mem hm]

/-- The squared intrinsic seminorm on the physical triangle with paper
index `n+1`, for order `r` and a velocity `v` on the slanted domain.
The identities below establish integrability on each triangle used. -/
noncomputable def patchEnergy (r : ℝ) (n : ℕ) (v : Velocity box) :=
  ∫ p in patchSet n ×ˢ patchSet n, differences r v p

/-- For any packet index `n` and subcritical order `r`, its normalized
velocity has an integrable local density and exactly the squared seminorm
with the common positive coefficient of the manuscript. -/
theorem packet_seminorm (hr : r ∈ Ioo (0:ℝ) (1/2)) (n : ℕ) :
    IntegrableOn (differences r (term n)) (patchSet n ×ˢ patchSet n) ∧
    0 < profileCost r/‖packet 0‖^2 ∧
    patchEnergy r n (term n)=profileCost r/‖packet 0‖^2*pitch (n+1)^(-2*r)/((n:ℝ)+1)^2 := by
  have he := patch_congr (term_patch n) r
  refine ⟨(patch_polynomial hr n).congr he.symm,
    div_pos (profileCost_pos hr) (sq_pos_of_pos (packet_pos _)),?_⟩
  rw [patchEnergy,integral_congr_ae he,patch_scaling,amplitude,neg_mul,
    Real.rpow_neg (pitch_pos _).le]
  simp only [div_eq_mul_inv,inv_pow,mul_pow,mul_inv]
  ring

/-- At every subcritical order `r`, the sum of squared local seminorms
of the normalized terms tends to infinity, starting at any index `k`. -/
theorem packet_partial_sums (hr : r ∈ Ioo (0:ℝ) (1/2)) (k : ℕ) :
    Tendsto (fun m => ∑ n ∈ Finset.range m, patchEnergy r (n+k) (term (n+k))) atTop atTop := by
  let u := fun n => patchEnergy r n (term n)
  have hu (n) : 0 ≤ u n := integral_nonneg (fun _ => by unfold differences; positivity)
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => hu (n+k))).mp ?_
  intro h
  have hs : Summable u := (summable_nat_add_iff k).mp h
  apply impossible_patch_bound (show 0 < 2*r from mul_pos (by norm_num) hr.1)
    (profileCost_pos hr) (b := 1)
  filter_upwards [hs.tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one)] with n hn
  change patchEnergy r n (term n) ≤ 1 at hn
  rw [patchEnergy,integral_congr_ae (patch_congr (term_patch n) r),patch_scaling] at hn
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (pitch_pos _) _)).mp hn

private theorem patch_sum_bound
    (hi : Integrable (differences r roughVelocity) ((area box).prod (area box))) (k m : ℕ) :
    ∑ n ∈ Finset.range m, patchEnergy r (n+k) roughVelocity ≤
      ∫ p, differences r roughVelocity p ∂(area box).prod (area box) := by
  let U := fun n => patchSet (n+k) ×ˢ patchSet (n+k)
  have h (n) : MeasurableSet (U n) :=
    isOpen_interior.measurableSet.prod isOpen_interior.measurableSet
  have hd {i j : ℕ} (hij : i ≠ j) : Disjoint (U i) (U j) :=
    disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp (patch_disjoint (fun he => hij (Nat.add_right_cancel he))) hx.1 hy.1
  have hl {V : Set (Plane × Plane)} (hv : V ⊆ box.region ×ˢ box.region) :
      volume.restrict V ≤ (area box).prod (area box) := by
    rw [Measure.volume_eq_prod,area,Measure.prod_restrict]
    exact Measure.restrict_mono_set _ hv
  have hm (n) : U n ⊆ box.region ×ˢ box.region :=
    prod_mono (patch_inside _) (patch_inside _)
  have he := integral_biUnion_finset (Finset.range m) (s := U) (fun n _ => h n)
    (fun _ _ _ _ hij => hd hij) (fun n _ => hi.mono_measure (hl (hm n)))
  unfold patchEnergy
  rw [← he]
  exact integral_mono_measure (hl (iUnion₂_subset fun n _ => hm n))
    (Eventually.of_forall fun _ => by unfold differences; positivity) hi

/-- For every `0 < r < 1/2`, sufficiently small triangles carry exactly
their own packet's energy in the full rough velocity. These integrable,
disjoint contributions have divergent partial sums, excluding membership
of the actual experimental datum in the fractional space of order `r`. -/
theorem rough_packet_series (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    (∃ k : ℕ, (∀ n, k ≤ n →
      IntegrableOn (differences r roughVelocity) (patchSet n ×ˢ patchSet n) ∧
      patchEnergy r n roughVelocity=patchEnergy r n (term n)) ∧
      Tendsto (fun m => ∑ n ∈ Finset.range m, patchEnergy r (n+k) roughVelocity) atTop atTop) ∧
    roughVelocity ∉ (fractionalClass Plane (area box) r).space := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp hat_tail.restrict
  have ht (n : ℕ) (hn : k ≤ n) :
      IntegrableOn (differences r roughVelocity) (patchSet n ×ˢ patchSet n) ∧
      patchEnergy r n roughVelocity=patchEnergy r n (term n) := by
    have he := patch_congr ((hk n hn).trans (term_patch n).symm) r
    exact ⟨(packet_seminorm hr n).1.congr he.symm,integral_congr_ae he⟩
  have hs : Tendsto (fun m => ∑ n ∈ Finset.range m, patchEnergy r (n+k) roughVelocity)
      atTop atTop := by
    refine (packet_partial_sums hr k).congr fun m => ?_
    exact Finset.sum_congr rfl fun n _ => (ht _ (Nat.le_add_left k n)).2.symm
  refine ⟨⟨k,ht,hs⟩,fun hh => ?_⟩
  have hi : Integrable (differences r roughVelocity) ((area box).prod (area box)) :=
    (mass_integrable (fractional_mem.mp hh)).congr (Eventually.of_forall (jump_sq _ _))
  obtain ⟨m,hm⟩ := (hs.eventually (eventually_gt_atTop
    (∫ p, differences r roughVelocity p ∂(area box).prod (area box)))).exists
  exact hm.not_ge (patch_sum_bound hi k m)

/-- The fixed experimental velocity has no positive Sobolev order.
Use the divergent local energies at low orders, the individual packet
obstruction up to order one and the ordinary weak gradient thereafter. -/
theorem no_positive_order (hr : 0 < r) :
    roughVelocity ∉ (positiveOrder box r).space := by
  intro h
  rcases lt_or_ge r 1 with hl|hl
  · rw [positiveOrder,if_pos hl] at h
    by_cases he : r < 1/2
    · exact (rough_packet_series ⟨hr,he⟩).2 h
    · exact no_fractional hat_tail hr h
  · exact no_first hat_tail (positiveOrder_first hl h).1

end CNSAV.Experiment
