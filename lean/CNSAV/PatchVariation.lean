import CNSAV.CriticalRestriction

/-! Nonconstancy and strict positivity of the intrinsic two-point integral on a patch. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}

/-- Two strict interior points exhibiting different velocities. -/
theorem profile_distinct : ∃ x ∈ interior reference, ∃ y ∈ interior reference,
    profile x ≠ profile y := by
  refine ⟨!₂[1/3,1/3],(reference_open _).mpr (by norm_num),
    !₂[1/4,1/4],(reference_open _).mpr (by norm_num),?_⟩
  intro h
  have he := congrArg (fun z : Plane => z 0) h
  norm_num [profile,dxTerms,dyTerms,evaluate,monomial] at he

/-- Nonconstancy persists after the physical change of variables
and multiplication by any positive coefficient. -/
theorem patch_distinct (n : ℕ) (ha : 0 < a) :
    ∃ x ∈ patchSet n, ∃ y ∈ patchSet n,
      a • curlBubble (patch n) x ≠ a • curlBubble (patch n) y := by
  obtain ⟨x,hx,y,hy,hne⟩ := profile_distinct
  refine ⟨(patch n).map x,((patch n).map_inside _).mpr hx,
    (patch n).map y,((patch n).map_inside _).mpr hy,?_⟩
  unfold patch
  rw [slant_curl,slant_curl]
  exact fun h => hne (smul_right_injective Plane (inv_pos.mpr (pitch_pos _)).ne'
    (smul_right_injective Plane ha.ne' h))

/-- On an open set, nonconstant continuous representatives give
a strictly positive seminorm whenever the density is integrable.
This argument makes no integrability assumption on the diagonal. -/
theorem variation_positive {U : Set Plane} {f : Plane → Plane}
    (ho : IsOpen U) (hc : Continuous f)
    (hv : ∃ x ∈ U, ∃ y ∈ U, f x ≠ f y)
    (hi : IntegrableOn (differences r f) (U ×ˢ U)) :
    0 < ∫ p in U ×ˢ U, differences r f p := by
  have h : 0 ≤ differences r f := fun p => div_nonneg (sq_nonneg _) (by positivity)
  refine lt_of_le_of_ne (integral_nonneg h) ?_
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg h hi).mp he.symm
  have he' : (fun p : Plane × Plane => f p.1) =ᵐ[volume.restrict (U ×ˢ U)]
      (fun p => f p.2) := by
    filter_upwards [hz] with p hp
    by_cases ht : p.1=p.2
    · rw [ht]
    · have hd : 0 < ‖p.1-p.2‖^(2+2*r) := Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr ht) _
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((div_eq_zero_iff.mp hp).resolve_right hd.ne')))
  obtain ⟨x,hx,y,hy,hn⟩ := hv
  exact hn (Measure.eqOn_open_of_ae_eq he' (ho.prod ho) (hc.comp continuous_fst).continuousOn
    (hc.comp continuous_snd).continuousOn (show (x,y) ∈ U ×ˢ U from ⟨hx,hy⟩))

end CNSAV.Experiment
