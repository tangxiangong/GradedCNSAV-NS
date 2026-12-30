import CNSAV.BoxMesh

/-! Uniform refinements preserve all three families of element boundaries, including the diagonals. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}

/-- Subdivision multiplies all three grid coordinates by the same
positive integer. -/
theorem line_mul (m k : ℕ) (l : Fin 3) (x : Plane) :
    line (m*k) l x=k*line m l x := by
  fin_cases l <;> simp [line,gridCoord_apply] <;> ring

/-- Any finer open triangle belongs to a single coarser open
triangle, with an arbitrary integral subdivision ratio. -/
theorem nested (hm : 0 < m) (h : m ∣ n) (D : Tile n) :
    ∃ u : Tile m, interior D.triangle.cell ⊆ interior u.triangle.cell := by
  rcases h with ⟨k,rfl⟩
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_mul_pos_left D.positive
  obtain ⟨x,hx⟩ := D.triangle.open_nonempty
  obtain ⟨u,hu⟩ := cover hm (D.subset_box (interior_subset hx))
  refine ⟨u,?_⟩
  intro y hy
  rw [inside]
  intro l
  have he := (u.closed _).mp hu l
  have hl := D.separates l (k*u.floor l)
  have hr := D.separates l (k*(u.floor l+1))
  simp only [line_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_lt_mul_iff_right₀ hk] at hl hr
  exact ⟨(hl.resolve_left (fun h => he.1.not_gt (h x hx))) y hy,
    (hr.resolve_right (fun h => he.2.not_gt (h x hx))) y hy⟩

/-- Restricting any degree-bounded vector field from the coarser
triangulation preserves its local degree. -/
theorem restrict (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) {f : Plane → Plane}
    (hf : PiecePoly (mesh hm) k f) : PiecePoly (mesh hn) k f := by
  intro i j
  obtain ⟨u,hu⟩ := nested hm h (enumerate _ i)
  obtain ⟨a,ha⟩ := listed hm u
  obtain ⟨p,hp,he⟩ := hf a j
  rw [ha] at he
  exact ⟨p,hp,ae_restrict_of_ae_restrict_of_subset hu he⟩

end Tile

end CNSAV.Experiment
