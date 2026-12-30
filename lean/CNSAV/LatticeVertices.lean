import CNSAV.LatticeStrips

/-! Identification of all integer coordinate points of an oriented mesh triangle. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}

/-- A vertex has integer coordinates in units of the parameter pitch. -/
def IntegralPoint (m : ℕ) (x : Plane) :=
  ∀ k, ∃ n : ℕ, gridCoord m k x=(n:ℝ)

private theorem integral_offset (u : Tile m) (x : Plane)
    (h : IntegralPoint m x) (hx : x ∈ u.triangle.cell) (l : Fin 2) :
    u.offset x l=0 ∨ u.offset x l=1 := by
  have hs (k : Fin 2) (n : ℕ) (e : gridCoord m k x=n) (a : ℕ)
      (he : gridCoord m k x ∈ Icc (a:ℝ) (a+1)) :
      gridCoord m k x-a=0 ∨ gridCoord m k x-a=1 := by
    rw [e] at he ⊢
    have ha : a ≤ n := by exact_mod_cast he.1
    have hn : n ≤ a+1 := by exact_mod_cast he.2
    rcases show n=a ∨ n=a+1 by omega with rfl|rfl <;> simp
  obtain ⟨n,hn⟩ := h l
  fin_cases l
  · exact hs 0 n hn u.i.val ((u.closed _).mp hx 0)
  · exact hs 1 n hn u.j.val ((u.closed _).mp hx 1)

private theorem unit_vertex {y : Plane} (hy : y ∈ reference)
    (a : y 0=0 ∨ y 0=1) (b : y 1=0 ∨ y 1=1) : y ∈ vertices := by
  have h := ((reference_iff _).mp hy).2.2
  change y ∈ ({0,axis 0,axis 1} : Set Plane)
  rcases a with a|a <;> rcases b with b|b
  · left; ext i; fin_cases i <;> simp [a,b]
  · right; right; ext i; fin_cases i <;> simp [a,b,axis]
  · right; left; ext i; fin_cases i <;> simp [a,b,axis]
  · linarith

/-- Intersection with the lattice gives exactly the three vertices. -/
theorem vertex_iff (u : Tile m) (x : Plane) :
    x ∈ u.triangle.map '' vertices ↔ x ∈ u.triangle.cell ∧ IntegralPoint m x := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨⟨y,subset_convexHull ℝ vertices hy,rfl⟩,fun k => ?_⟩
    have h (j : Fin 2) : y j=0 ∨ y j=1 := by
      simp only [vertices,mem_insert_iff,mem_singleton_iff] at hy
      rcases hy with rfl|rfl|rfl <;> fin_cases j <;> simp
    have he (a : ℕ) (j : Fin 2) :
        ∃ n : ℕ, (if u.upper then 1-y j else y j)+(a:ℝ)=(n:ℝ) := by
      rcases h j with h|h <;> cases hu : u.upper <;> simp [h] <;>
        first | exact ⟨a,rfl⟩ | exact ⟨a+1,by push_cast; ring⟩
    fin_cases k
    · change ∃ n : ℕ, gridCoord m 0 (u.triangle.map y)=(n:ℝ)
      rw [u.horizontal_map]
      exact he _ _
    · change ∃ n : ℕ, gridCoord m 1 (u.triangle.map y)=(n:ℝ)
      rw [u.vertical_map]
      exact he _ _
  · rintro ⟨hx,hi⟩
    have ha := u.integral_offset x hi hx 0
    have hb := u.integral_offset x hi hx 1
    obtain ⟨y,hy,rfl⟩ := hx
    refine ⟨y,unit_vertex hy ?_ ?_,rfl⟩ <;>
      rw [u.map_offset] at ha hb <;> cases hu : u.upper <;> simp [hu] at ha hb <;>
      first | assumption | rcases ha with h|h <;> first | left; linarith | right; linarith |
        rcases hb with h|h <;> first | left; linarith | right; linarith

end Tile

end CNSAV.Experiment
