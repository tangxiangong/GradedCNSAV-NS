import CNSAV.MixedWeights

/-! The cubic barycentric product is dominated by every quadratic edge bubble on a closed triangle. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}

/-- Any ordering of the three distinct barycentric directions gives
the same cubic product. -/
theorem cubic (T : Triangle) (x : Plane) (hl : l ≠ m) (hr : r₁ ≠ l) (hs : r₁ ≠ m) :
    T.bubble x=bary T l x*bary T m x*bary T r₁ x := by
  fin_cases l <;> fin_cases m <;> fin_cases r₁ <;>
    simp [Triangle.bubble,bary] at hl hr hs ⊢
  all_goals ring_nf
  all_goals simp

/-- Both ends of the unit interval bound the local volume bubble. -/
theorem bubble_interval (hx : x ∈ T.cell) : T.bubble x ∈ Icc (0:ℝ) 1 := by
  rw [cubic T x (l := 0) (m := 1) (r₁ := 2) (by decide) (by decide) (by decide)]
  have e (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : a*b ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg ha.1 hb.1,mul_le_one₀ ha.2 hb.1 hb.2⟩
  exact e _ _ (e _ _ (interval hx _) (interval hx _)) (interval hx _)

/-- An edge bubble controls the cubic bubble uniformly, including the closed boundary. -/
theorem edge_dominates (hx : x ∈ T.cell) (hne : l ≠ m) : T.bubble x ≤ bary T l x*bary T m x := by
  obtain ⟨k,hk,hm⟩ := Red.third l m
  rw [cubic T x hne hk hm]
  exact mul_le_of_le_one_right (mul_nonneg (interval hx l).1 (interval hx m).1) (interval hx k).2

end Mixed

end CNSAV.Domain
