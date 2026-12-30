import CNSAV.PatchScaling
import CNSAV.JumpBounds

/-! Nonmembership of the fixed L² datum at all positive first-difference orders. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}

/-- A finite intrinsic norm would bound the sum density on each
individual patch by the same number. -/
theorem fractional_patch_bound (hu : TailZero u)
    (hh : critical u ∈ (fractionalClass Plane (area box) r).space) :
    ∃ b : ℝ, ∀ᶠ n in atTop,
      0 < profileCost r*amplitude n^2/pitch (n+1)^(2*r) ∧
      profileCost r*amplitude n^2/pitch (n+1)^(2*r) ≤ b := by
  let μ := (area box).prod (area box)
  let f := fun p => ‖jump r (critical u) p‖^2
  have h : Integrable f μ := mass_integrable (fractional_mem.mp hh)
  refine ⟨∫ p, f p ∂μ,?_⟩
  filter_upwards [hu.restrict] with n hn
  let U := patchSet n
  let v (z : Plane) := amplitude n • curlBubble (patch n) z
  have hm : volume.restrict (U ×ˢ U) ≤ μ := by
    rw [Measure.volume_eq_prod]
    unfold μ area
    rw [Measure.prod_restrict]
    exact Measure.restrict_mono_set _ (prod_mono (patch_inside n) (patch_inside n))
  have he : f =ᵐ[volume.restrict (U ×ˢ U)] differences r v := by
    have h₁ := jump_congr hn r
    rw [Measure.prod_restrict,← Measure.volume_eq_prod] at h₁
    filter_upwards [h₁] with p hp
    exact (congrArg (fun z : Plane => ‖z‖^2) hp).trans (jump_sq r v p)
  have hi := (h.mono_measure hm).congr he
  rw [← patch_scaling]
  refine ⟨variation_positive isOpen_interior
    (continuous_const.smul (curl_degree (patch n)).smooth.continuous)
    (patch_distinct n (amplitude_pos n)) hi,?_⟩
  exact (integral_congr_ae he.symm).le.trans
    (integral_mono_measure hm (Eventually.of_forall fun _ => sq_nonneg _) h)

/-- No positive order is possible for the intrinsic first differences.
In particular this excludes every fractional Sobolev space of order
strictly between zero and one. -/
theorem no_fractional (hu : TailZero u) (hr : 0 < r) :
    critical u ∉ (fractionalClass Plane (area box) r).space := by
  intro h
  obtain ⟨b,hb⟩ := fractional_patch_bound hu h
  obtain ⟨n,hn⟩ := hb.exists
  have hp (n : ℕ) := Real.rpow_pos_of_pos (pitch_pos (n+1)) (2*r)
  have hc : 0 < profileCost r := by
    have hd := (lt_div_iff₀ (hp n)).mp hn.1
    rw [zero_mul] at hd
    exact pos_of_mul_pos_left hd (sq_nonneg _)
  exact impossible_patch_bound (show 0 < 2*r by positivity) hc (b := b)
    (hb.mono fun i hi => (div_le_iff₀ (hp i)).mp hi.2)

end CNSAV.Experiment
