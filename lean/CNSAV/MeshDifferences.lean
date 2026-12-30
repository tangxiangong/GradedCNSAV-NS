import CNSAV.ExperimentErrors
import CNSAV.CubicDifferences

/-! Spatial differences and their change under time refinement on a common physical triangulation. -/

namespace CNSAV.Experiment
open FEM Domain Set Filter Paper Paper.Partition
open scoped RealInnerProductSpace Topology

variable {A β α d p : ℝ} {k m n i : ℕ} {e : Element} {l : Level box A e}
variable {G ε : ℝ} {f : ℝ → Velocity box} {c : TimeChoice} {z : Datum}
    {D : Ioo (0:ℝ) (1/2) → SpatialChoice} {g s : Schedule 1 α G}
variable {h : FittedStudy l k z f α G d c D} {a : Assembly l} {r : Rules (dyadic k) z.order}
    {N j L : ℕ} {t : ℕ → ℝ}
variable {k' j' : ℕ} {l' : Level box A e}
    {h' : FittedStudy l' k' z f α G d c D}
    {a' : Assembly l'} {r' : Rules (dyadic k') z.order}

/-- The terminal velocity embedded in the ambient space. -/
def Arrays.finalValue (g : Schedule 1 α G) (v : MainArrays h a r g) : Velocity box :=
  v.U (g.N+2)

/-- Terminal total error on the experiment's actual spatial size. -/
theorem Arrays.total (g : Schedule 1 α G) (v : MainArrays h a r g)
    (ht : g.size ≤ c.step) (ε : Ioo (0:ℝ) (1/2)) :
    ‖v.finalValue g-f 1‖ ≤ |(D ε).bound ε 1| *(Tile.size (2^k))^(2-2*(ε:ℝ))+
      |c.rates.mass| *g.size^2 := by
  obtain ⟨w⟩ := h.mixed
  have ht := (h.estimates ε ε.prop).positive_total w (v.mainRun g) ht ε.prop.2
    zero_lt_one (m := g.N+2) (by omega) le_rfl g.grid.final.ge
  rw [g.grid.final,Real.one_rpow,mul_one,Real.one_rpow,mul_one,h.data.mesh.1] at ht
  exact ht

/-- All terminal functions are represented exactly on any finer
dyadic mesh, including the case of no spatial refinement. -/
theorem Arrays.final_cubic (g : Schedule 1 α G) (v : MainArrays h a r g)
    (hk : k ≤ j') : Cubic (by positivity : 0 < 2^j') (v.finalValue g) :=
  cubic_refine h.data.mesh _ (pow_dvd_pow 2 hk) (l.space.pair.member (v.U (g.N+2)))

/-- On a common finer mesh, integration of a difference and of its
change under time refinement is exact in mass and gradient. -/
theorem common_mesh (g s : Schedule 1 α G)
    (u : MainArrays h a r g) (v : MainArrays h' a' r' g)
    (y : MainArrays h a r s) (w : MainArrays h' a' r' s)
    (hk : k ≤ j') (hk' : k' ≤ j') (q : Rules (dyadic j') 6) :
    let B := u.finalValue g-v.finalValue g
    let B' := y.finalValue s-w.finalValue s
    ∀ b ∈ ({B,B-B'} : Set (Velocity box)),
    ∃ p, Values (dyadic j') b 3 p ∧
      (∑ i, (q i).apply (fun x => ‖p i x‖^2))=‖b‖^2 ∧
      (∑ i, (q i).apply (fun x => ‖jacobian (p i) x‖^2))=‖grad box b‖^2 := by
  have hu := (u.final_cubic g hk).sub (v.final_cubic g hk')
  have hv := (y.final_cubic s hk).sub (w.final_cubic s hk')
  intro B B' b hb
  rcases hb with rfl|hb
  · exact hu.norms q
  rw [Set.mem_singleton_iff] at hb
  rw [hb]
  exact (hu.sub hv).norms q

end CNSAV.Experiment
