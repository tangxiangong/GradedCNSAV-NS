import CNSAV.SmoothCore
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! Closed convex separation of a compact interior support from the physical boundary. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {L : Plane → Plane →L[ℝ] ℝ} {x y z : Plane} {s t : ℝ}

/-- A closed convex intermediate set between a compact support
and the boundary. The uniform distance requirement is convex
because every translated open ball stays inside the domain. -/
theorem support_body {S : Set Plane} (hc : IsCompact S) (h : S ⊆ Ω.region) :
    ∃ K, IsClosed K ∧ Convex ℝ K ∧ S ⊆ K ∧ K ⊆ Ω.region := by
  obtain ⟨δ,hδ,hb⟩ := hc.exists_cthickening_subset_open Ω.isOpen h
  let K := ⋂ y ∈ Ω.regionᶜ, {x : Plane | δ ≤ dist y x}
  have he (x : Plane) : x ∈ K ↔ ∀ y ∉ Ω.region, δ ≤ dist y x := by simp [K]
  have ha {x : Plane} (hx : x ∈ K) {z : Plane} (hz : ‖z‖ < δ) : x+z ∈ Ω.region := by
    by_contra hn
    have ht := (he x).mp hx (x+z) hn
    rw [dist_eq_norm,add_sub_cancel_left] at ht
    exact hz.not_ge ht
  refine ⟨K,isClosed_biInter (fun _ _ => isClosed_le continuous_const
    (continuous_const.dist continuous_id)),?_,?_,?_⟩
  · intro x hx y hy a b h₁ h₂ h₃
    apply (he _).mpr
    intro z hz
    by_contra! ht
    let u := z-(a • x+b • y)
    have hu : ‖u‖ < δ := by rwa [dist_eq_norm] at ht
    have hn := Ω.convex (ha hx hu) (ha hy hu) h₁ h₂ h₃
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,h₃,one_smul] at hn
    exact hz (by simpa [u] using hn)
  · intro x hx
    apply (he _).mpr
    intro y hy
    exact le_of_not_gt (fun ht => hy (hb (mem_cthickening_of_dist_le _ x _ _ hx ht.le)))
  · intro x hx
    simpa using ha hx (z := 0) (by simpa using hδ)

/-- A point outside the closed support body can be joined through
an exterior half space to a point on one of two vertical sides of
a box. The separating functional decides which side to use. -/
theorem exterior_side {K : Set Plane} (hc : IsClosed K) (hk : Convex ℝ K)
    (hx : x ∉ K) (R : ℝ) :
    ∃ U, Convex ℝ U ∧ Disjoint U K ∧ x ∈ U ∧ ∃ y ∈ U, R ≤ y 0 ∨ y 0 ≤ -R := by
  obtain ⟨L,c,hL,h⟩ := geometric_hahn_banach_closed_point hk hc hx
  refine ⟨{y | c ≤ L y},convex_halfSpace_ge L.isLinear c,
    disjoint_left.mpr (fun z hz hz' => (hL z hz').not_ge hz),h.le,?_⟩
  let a := |R|+|x 0|
  have ha : 0 ≤ a := by unfold a; positivity
  rcases le_total 0 (L (axis 0)) with h₁|h₁
  · refine ⟨x+a • axis 0,?_,Or.inl ?_⟩
    · simp only [mem_setOf_eq,map_add,map_smul,smul_eq_mul]
      exact h.le.trans (le_add_of_nonneg_right (mul_nonneg ha h₁))
    simp [axis,a]
    linarith only [le_abs_self R,neg_le_abs (x 0)]
  · refine ⟨x-a • axis 0,?_,Or.inr ?_⟩
    · simp only [mem_setOf_eq,map_sub,map_smul,smul_eq_mul]
      exact h.le.trans (by linarith only [mul_nonpos_of_nonneg_of_nonpos ha h₁])
    simp [axis,a]
    linarith only [le_abs_self R,le_abs_self (x 0)]

end CNSAV.Domain
