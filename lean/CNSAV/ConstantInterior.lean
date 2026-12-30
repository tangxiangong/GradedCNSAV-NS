import CNSAV.InteriorKernel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Constancy from zero weak gradient via interior mollification and L² convergence. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {O : Set Plane} {s : ℝ} {k : Plane → ℝ} {X : Whole ℝ} {x y : Plane}

/-- One sequence of mollifiers with almost everywhere pointwise convergence. -/
theorem convolution_subsequence (X : Whole ℝ) :
    ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝[>] 0) ∧
      ∀ᵐ t ∂volume, Tendsto (fun n => convolve (scaledDensity (s n)) X t) atTop (𝓝 (X t)) := by
  have ht := (regularize_limit X).comp radiusSeq_limit
  obtain ⟨φ,hφ,hg⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let s := radiusSeq ∘ φ
  have hp (n) : 0 < s n := radiusSeq_pos _
  refine ⟨s,hp,radiusSeq_limit.comp hφ.tendsto_atTop,?_⟩
  have he (n) : regularize ℝ (s n) X =ᵐ[volume] convolve (scaledDensity (s n)) X := by
    rw [regularize_eq (hp n)]
    exact (scaled_density (hp n)).toKernel.mass_ae X
  filter_upwards [hg,ae_all_iff.mpr he] with t h₁ h₂
  exact h₁.congr' (Eventually.of_forall h₂)

private theorem whole_constant (ho : IsOpen O) (hc : Convex ℝ O)
    (hz : ∀ j : Fin 2, Partial O (axis j) X 0) :
    ∃ c : ℝ, X =ᵐ[volume.restrict O] (fun _ => c) := by
  obtain ⟨s,hp,hs,h⟩ := convolution_subsequence X
  let g (t : Plane) := fun n => convolve (scaledDensity (s n)) X t
  have he {t z : Plane} (ht : t ∈ O) (hu : z ∈ O) : g t =ᶠ[atTop] g z := by
    filter_upwards [hs.eventually (buffered_eventually ho ht),
      hs.eventually (buffered_eventually ho hu)] with n h₁ h₂
    exact (scaled_density (hp n)).equal_on hc hz h₁ h₂
  by_cases ha : ∃ z ∈ O, Tendsto (g z) atTop (𝓝 (X z))
  · obtain ⟨z,hu,hl⟩ := ha
    refine ⟨X z,(ae_restrict_iff' ho.measurableSet).mpr ?_⟩
    filter_upwards [h] with t ht hto
    exact tendsto_nhds_unique (ht.congr' (he hto hu)) hl
  · refine ⟨0,(ae_restrict_iff' ho.measurableSet).mpr ?_⟩
    filter_upwards [h] with t ht hto
    exact False.elim (ha ⟨t,hto,ht⟩)

/-- An L² scalar on an open convex set with zero weak derivatives
along both axes agrees almost everywhere with a single constant. -/
theorem weak_constant {φ : Plane → ℝ} (ho : IsOpen O) (hc : Convex ℝ O)
    (hm : MemLp φ 2 (volume.restrict O)) (hz : ∀ j : Fin 2, Partial O (axis j) φ 0) :
    ∃ c : ℝ, φ =ᵐ[volume.restrict O] (fun _ => c) := by
  have h := (memLp_indicator_iff_restrict ho.measurableSet).mpr hm
  let X := h.toLp _
  have he : X =ᵐ[volume.restrict O] φ :=
    EventuallyEq.trans (ae_restrict_of_ae h.coeFn_toLp) (indicator_ae_eq_restrict ho.measurableSet)
  obtain ⟨c,ht⟩ := whole_constant (X := X) ho hc
    (fun j => (hz j).localize ho Subset.rfl he.symm EventuallyEq.rfl)
  exact ⟨c,he.symm.trans ht⟩

end CNSAV.Domain
