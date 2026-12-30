import CNSAV.RedNodes

/-! Old vertex weights exposing exactly the common midpoints of two prescribed children. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
open Fan
namespace Red

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}
variable {h A : ℝ} {n : ℕ} {m : Triangulation Ω n h A}
    {k l : Option (Fin 3)} {f : Plane → ℝ} {a₀ b₀ : Option Plane}

/-- A distinguished old point can occur twice in an admissible pair
only for its own corner. -/
theorem no_double (ha : Allowed a₀ x y) (hn : a₀ ≠ some p) : x ≠ p ∨ y ≠ p := by
  by_contra! h
  rw [h.1,h.2] at ha
  cases a₀ <;> simp [Allowed] at ha hn
  exact hn ha.symm

/-- Two different children in one parent are separated by the half
level of a single nodal hat, with the sign determined by orientation. -/
theorem local_weights (a₀ b₀ : Option Plane) :
    ∃ (g : Plane → ℝ) (d : ℝ), (∀ x y, Allowed a₀ x y → g x+g y ≤ d) ∧
      (∀ x y, Allowed b₀ x y → d ≤ g x+g y) ∧
      (∀ x y, Allowed a₀ x y → g x+g y=d → Allowed b₀ x y) := by
  classical
  by_cases e : a₀=b₀
  · subst b₀
    exact ⟨fun _ => 0,0,by simp,by simp,fun _ _ ha _ => ha⟩
  cases b₀ with
  | some p =>
    refine ⟨fun z => if z=p then 1 else 0,1,?_,?_,?_⟩
    · intro x y ha
      rcases no_double ha e with h|h <;> simp [h] <;> split <;> norm_num
    · intro x y ha
      change x=p ∨ y=p at ha
      rcases ha with rfl|rfl <;> simp <;> split <;> norm_num
    · intro x y _ eq
      change x=p ∨ y=p
      by_contra! hn
      norm_num [hn.1,hn.2] at eq
  | none =>
    obtain _|p := a₀
    · exact (e rfl).elim
    refine ⟨fun z => if z=p then -1 else 0,-1,?_,?_,?_⟩
    · intro x y ha
      change x=p ∨ y=p at ha
      rcases ha with rfl|rfl <;> simp <;> split <;> norm_num
    · intro x y ha
      rcases no_double ha (show (none : Option Plane) ≠ some p by simp) with h|h <;>
        simp [h] <;> split <;> norm_num
    · intro x y _ eq hxy
      subst y
      by_cases h : x=p <;> norm_num [h] at eq

/-- Penalizing old vertices outside the second parent makes equality
require membership of both endpoints in that parent. -/
theorem weights (K : Set Plane) (a₀ b₀ : Option Plane) :
    ∃ (f : Plane → ℝ) (d : ℝ), (∀ x y, Allowed a₀ x y → f x+f y ≤ d) ∧
      (∀ x ∈ K, ∀ y ∈ K, Allowed b₀ x y → d ≤ f x+f y) ∧
      (∀ x y, Allowed a₀ x y → f x+f y=d → x ∈ K ∧ y ∈ K ∧ Allowed b₀ x y) := by
  classical
  obtain ⟨g,d,hl,hr,he⟩ := local_weights a₀ b₀
  refine ⟨fun x => g x-if x ∈ K then 0 else 1,d,?_,?_,?_⟩
  · intro x y ha
    dsimp only
    split_ifs <;> linarith only [hl x y ha]
  · intro x hx y hy ha
    simpa [hx,hy] using hr x y ha
  · intro x y ha eq
    dsimp only at eq
    split_ifs at eq with hx hy <;> try linarith only [hl x y ha,eq]
    exact ⟨hx,hy,he x y ha (by simpa using eq)⟩

end Red

end CNSAV.FEM
