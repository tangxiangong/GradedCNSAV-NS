import CNSAV.UniformSize
import CNSAV.TileCover
import CNSAV.ConformingTiles

/-! The actual uniform experimental triangulation for every positive subdivision count. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}

/-- Exact count of oriented triangles used by the experiment. -/
theorem card (m : ℕ) : Fintype.card (Tile m)=2*m^2 := by
  let e : Tile m ≃ Fin m × Fin m × Bool :=
    ⟨fun u => (u.i,u.j,u.upper),fun a => ⟨a.1,a.2.1,a.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Fintype.card_congr e]
  simp
  ring

/-- Enumeration by a single index, independent of the finite element pair. -/
noncomputable def enumerate (m : ℕ) := (Fintype.equivFinOfCardEq (card m)).symm

/-- The physical triangulation with the same size and regularity
constants as in the convergence theorem. -/
noncomputable def mesh (hm : 0 < m) : Triangulation box (2*m^2) (size m) shapeBound where
  elem i := (enumerate m i).triangle
  cover := by
    change (⋃ i, (enumerate m i).triangle.cell)=closure (interior closedBox)
    rw [box_closure]
    apply Subset.antisymm
    · exact iUnion_subset fun i => (enumerate m i).subset_box
    · intro x hx
      obtain ⟨u,hu⟩ := cover hm hx
      obtain ⟨i,rfl⟩ := (enumerate m).surjective u
      exact mem_iUnion.mpr ⟨i,hu⟩
  disjoint _ _ h := disjoint ((enumerate m).injective.ne h)
  conforming _ _ _ := conforming _ _
  diameter _ := (diameter _).le
  largest := ⟨⟨0,by positivity⟩,diameter _⟩
  shape _ := regular _

/-- Every parametrized tile occurs in the finite mesh. -/
theorem listed (hm : 0 < m) (u : Tile m) :
    ∃ i, (mesh hm).elem i=u.triangle := by
  obtain ⟨i,rfl⟩ := (enumerate m).surjective u
  exact ⟨i,rfl⟩

end Tile

end CNSAV.Experiment
