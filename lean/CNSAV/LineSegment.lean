import CNSAV.SupportCoordinates

/-! Endpoints of a finite set on a supporting line of the polygon. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- The coordinate interval along a level line is the physical segment. -/
theorem interval_segment (h : Transverse L H) (hx : L x=L y)
    (hz : L z=L y) (h₀ : H x ≤ H z) (h₁ : H z ≤ H y) : z ∈ segment ℝ x y := by
  have hu : H z ∈ segment ℝ (H x) (H y) := by
    rw [segment_eq_Icc (h₀.trans h₁)]
    exact ⟨h₀,h₁⟩
  obtain ⟨a,b,ha,hb,e,he⟩ := hu
  refine ⟨a,b,ha,hb,e,h _ _ ?_ ?_⟩
  · rw [map_add,map_smul,map_smul,hx,← add_smul,e,one_smul,hz]
  · rw [map_add,map_smul,map_smul,he]

/-- Two different elements of the level set force distinct coordinate extrema. -/
theorem extremes (h : Transverse L H) (hL : ∀ z ∈ S, L z=d)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hu : u ∈ S) (hv : v ∈ S)
    (h₀ : ∀ z ∈ S, H u ≤ H z) (h₁ : ∀ z ∈ S, H z ≤ H v) :
    u ≠ v ∧ convexHull ℝ S=segment ℝ u v := by
  have hc : S ⊆ segment ℝ u v := fun z hz =>
    interval_segment h ((hL u hu).trans (hL v hv).symm)
      ((hL z hz).trans (hL v hv).symm) (h₀ z hz) (h₁ z hz)
  refine ⟨?_,Subset.antisymm (convexHull_min hc (convex_segment _ _))
    (segment_subset_convexHull hu hv)⟩
  rintro rfl
  rw [segment_same] at hc
  exact hne ((show x=u from hc hx).trans (show y=u from hc hy).symm)

/-- The hull of all maximizing generators is the entire exposed face. -/
theorem level_eq (h : Support (convexHull ℝ S) L d) :
    {z ∈ convexHull ℝ S | L z=d}=convexHull ℝ {z ∈ S | L z=d} := by
  have hle := fun z hz => h.bound z (subset_convexHull ℝ S hz)
  apply Subset.antisymm
  · exact fun _ hz => on_level hle hz.1 hz.2
  · intro z hz
    refine ⟨convexHull_mono (show {z ∈ S | L z=d} ⊆ S from fun _ he => he.1) hz,?_⟩
    apply convexHull_min (t := {z | L z=d}) _ _ hz
    · exact fun _ he => he.2
    · intro x hx y hy a b _ _ e
      change L x=d at hx
      change L y=d at hy
      change L _=_
      rw [map_add,map_smul,map_smul,hx,hy,← add_smul,e,one_smul]

end Fan

end CNSAV.FEM
