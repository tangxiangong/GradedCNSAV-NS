import CNSAV.VertexFormula
import CNSAV.PlaneDeterminant
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Intersections of finite convex hulls with supporting lines of a bounded plane polygon. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- A supporting level in the original plane coordinates. -/
structure Support (K : Set Plane) (L : Plane →L[ℝ] ℝ) (d : ℝ) : Prop where
  /-- A half-plane contains all points of the set. -/
  bound : ∀ x ∈ K, L x ≤ d
  /-- The level does not contain the whole set. -/
  proper : ∃ x ∈ K, L x < d

/-- A linear upper bound on generators holds on the entire convex hull. -/
theorem hull_le (h : ∀ x ∈ S, L x ≤ d) (hx : x ∈ convexHull ℝ S) : L x ≤ d :=
  convexHull_min (t := {z | L z ≤ d}) (fun y hy => h y hy)
    (convex_halfSpace_le L.toLinearMap.isLinear d) hx

/-- A positive weight of a strict sublevel point forces strict inequality. -/
theorem strict_left (ha : 0 < a) (hb : 0 ≤ b) (he : a+b=1)
    (hx : L x < d) (hy : L y ≤ d) : L (a • x+b • y) < d := by
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,he,one_mul])

/-- Intersecting a hull with a supporting line uses precisely the
generators that already lie on the line. -/
theorem on_level (h : ∀ x ∈ S, L x ≤ d) (hx : x ∈ convexHull ℝ S) (he : L x=d) :
    x ∈ convexHull ℝ {y ∈ S | L y=d} := by
  let W := convexHull ℝ {y ∈ S | L y=d}
  let P := {z | L z ≤ d ∧ (L z=d → z ∈ W)}
  have hS : S ⊆ P := by
    intro y hy
    exact ⟨h y hy,fun e => subset_convexHull ℝ _ ⟨hy,e⟩⟩
  have hc : Convex ℝ P := by
    intro y hy z hz a b ha hb e
    refine ⟨(convex_halfSpace_le L.toLinearMap.isLinear d) hy.1 hz.1 ha hb e,?_⟩
    intro heq
    rcases ha.eq_or_lt with h₀|ha
    · subst a
      simp only [zero_add] at e
      subst b
      simpa using hz.2 (by simpa using heq)
    rcases hb.eq_or_lt with h₀|hb
    · subst b
      simp only [add_zero] at e
      subst a
      simpa using hy.2 (by simpa using heq)
    apply convex_convexHull ℝ _ (hy.2 _) (hz.2 _) ha.le hb.le e
    · exact hy.1.eq_or_lt.resolve_right fun hlt =>
        (strict_left ha hb.le e hlt hz.1).ne heq
    · rw [add_comm] at heq e
      exact hz.1.eq_or_lt.resolve_right fun hlt =>
        (strict_left hb ha.le e hlt hy.1).ne heq
  exact (convexHull_min hS hc hx).2 he

/-- An interior point of a set cannot lie on a proper supporting line. -/
theorem Support.strict (h : Support K L d) (hx : x ∈ interior K) : L x < d := by
  obtain ⟨y,hy,he⟩ := h.proper
  refine (h.bound _ (interior_subset hx)).lt_of_ne ?_
  intro eq
  have ht : Tendsto (fun t : ℝ => x+t • (x-y)) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x+t • (x-y)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht₀,hm⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • (x-y) ∈ K from ht (mem_interior_iff_mem_nhds.mp hx))).exists
  have hu := h.bound _ hm
  rw [map_add,map_smul,smul_eq_mul,map_sub,eq] at hu
  exact (lt_add_of_pos_right d (mul_pos (show 0 < t from ht₀) (sub_pos.mpr he))).not_ge hu

end Fan

end CNSAV.FEM
