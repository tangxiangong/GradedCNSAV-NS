import CNSAV.HatAlignment
import CNSAV.ExactTruncation

/-! The explicitly evaluable first and truncated second initial data on the quadrature nodes. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}
variable {D : Tile (2^k)}

/-- Value of a single normalized compact packet at any point, using
the same strict interior test as the numerical implementation. -/
noncomputable def packetValue (n : ℕ) (x : Plane) :=
  amplitude n • (patchSet n).indicator (curlBubble (patch n)) x

/-- The finite function to integrate at subdivision depth `k`. -/
noncomputable def initialValue (k : ℕ) (x : Plane) :=
  turn hatGradient x+∑ n ∈ Finset.range k, packetValue n x

/-- The finite function represents exactly the finite truncation on
the physical domain, including when several patches are retained. -/
theorem initial_representative (k : ℕ) :
    rep (truncateAt hatVelocity k) =ᵐ[area box] initialValue k := by
  have h (n) : rep (term n) =ᵐ[volume] packetValue n := by
    filter_upwards [rep_smul (amplitude n) (packet n),(packet_stream n).velocity] with z hz ht
    rw [term,hz,Pi.smul_apply,ht,packetValue]
  have ht := (rep_add hatVelocity (∑ i ∈ Finset.range k, term i)).trans
    (hat_exists.choose_spec.velocity.add (rep_finset (Finset.range k) term))
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_of_ae (ae_all_iff.mpr h),
    ae_restrict_mem box.isOpen.measurableSet] with z hz hh he
  rw [truncateAt,hz,Pi.add_apply,indicator_of_mem he,initialValue]
  exact congrArg _ (Finset.sum_congr rfl (fun i _ => hh i))

/-- The strict interior sum on a resolved tile has degree five.
For an exterior tile it is identically zero. -/
theorem packet_degree (hn : n < k) (D : Tile (2^k)) :
    OpenVector D.triangle 5 (packetValue n) := by
  intro j
  rcases resolved hn D with h|h
  · refine ⟨_,((curl_degree (patch n)) j).scale (amplitude n),?_⟩
    intro x hx
    simp [packetValue,h hx]
  · refine ⟨_,(FEM.Polynomial.constant 0).mono (by decide),?_⟩
    intro x hx
    simp [packetValue,indicator_of_notMem (disjoint_left.mp h hx)]

/-- Open-cell degree bound for the whole input passed to quadrature
on the dyadic mesh, with all knot lines present. -/
theorem initial_degree (hk : 3 ≤ k) (D : Tile (2^k)) :
    OpenVector D.triangle 5 (initialValue k) := by
  have hm : 8 ∣ 2^k := pow_dvd_pow 2 hk
  have hb := hat_velocity_degree hm D
  have h (n) (hn : n ≤ k) : OpenVector D.triangle 5 (initialValue n) := by
    induction n with
    | zero =>
      intro i
      simpa [initialValue] using (hb i).mono (show 1 ≤ 5 by decide)
    | succ n ih =>
      intro i
      have h₁ := ih (by omega) i
      have h₂ := packet_degree (n := n) hn D i
      simpa [initialValue,Finset.sum_range_succ,← add_assoc] using h₁.add h₂
  exact h k (le_refl _)

end CNSAV.Experiment
