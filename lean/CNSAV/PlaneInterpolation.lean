import CNSAV.PlaneInfinity
import CNSAV.FractionalCore
import CNSAV.ModulusBudget
import CNSAV.InterpolationConstants

/-! The unrestricted interpolation and Sobolev estimates on the full plane. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}

/-- Real interpolation, both compact cores and both full-plane
embeddings, at a common constant independent of the mesh. -/
theorem ordinary_plane (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ C : ℝ, 1 ≤ C ∧ OrdinaryPlane r C := by
  obtain ⟨A,ha,h⟩ := Upper.plane_budget hr
  obtain ⟨c,hc⟩ := Critical.full_density
  obtain ⟨D,hd⟩ := Upper.high_embedding hr
  obtain ⟨C,h₀,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop A).and ((eventually_ge_atTop (Critical.cost r c)).and
      (eventually_ge_atTop D)))).exists
  refine ⟨C,h₀,?_,fun _ hz => (Upper.first_low hr (smooth_subset_first hz)).1,
    Upper.smooth_high hr,Upper.low_core hr,Upper.high_core hr,?_,?_⟩
  · intro z hz
    have hn := (wholeLow r).nonneg z
    exact budget_enlarge (h _ hz) (mul_nonneg ha hn) (mul_le_mul_of_nonneg_right h₁ hn)
  · intro z hz
    obtain ⟨hm,he⟩ := Critical.embedding hr hc (v := z) hz
    exact ⟨hm,he.trans (mul_le_mul_of_nonneg_right h₂ ((wholeLow r).nonneg z))⟩
  · intro z hz
    obtain ⟨hm,he⟩ := hd z hz
    exact ⟨hm,he.trans (mul_le_mul_of_nonneg_right h₃ ((wholeHigh r).nonneg z))⟩

end CNSAV.Domain
