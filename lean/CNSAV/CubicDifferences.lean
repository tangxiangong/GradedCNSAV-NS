import CNSAV.NestedTiles
import CNSAV.FormValues
import CNSAV.LevelAnalysis

/-! Exact common-space representation of velocity differences on nested spatial meshes. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}
variable {A : ℝ} {e : Element} {l : Level box A e}

/-- The continuous piecewise cubic velocity space with no-slip trace.
Matching of traces is encoded by the global weak derivatives. -/
def Cubic (hm : 0 < m) (v : Velocity box) :=
  v ∈ dir box ∧ PiecePoly (Tile.mesh hm) 3 (rep v)

/-- A Taylor–Hood or MINI test function belongs to the cubic
space on every refined grid. -/
theorem cubic_refine {hm : 0 < m} (ha : l.onMesh (Tile.mesh hm))
    (hn : 0 < n) (h : m ∣ n) (hv : v ∈ l.space.pair.vel) : Cubic hn v := by
  refine ⟨l.space.pair.dir hv,Tile.restrict hm hn h ?_⟩
  obtain ⟨_,he,hi⟩ := ha
  intro i j
  obtain ⟨a,rfl⟩ := (finCongr he).surjective i
  have hc := l.shapes.cubic hv a j
  rw [hi] at hc
  exact hc

/-- In particular, the difference of two velocities on grids
dividing the finest mesh, and differences of those differences, are exact. -/
theorem Cubic.sub {hm : 0 < m} (hu : Cubic hm u) (hv : Cubic hm v) :
    Cubic hm (u-v) := by
  refine ⟨(dir box).sub_mem hu.1 hv.1,?_⟩
  intro i j
  obtain ⟨p,hp,he⟩ := hu.2.sub hv.2 i j
  exact ⟨p,hp,EventuallyEq.trans
    (ae_restrict_of_ae ((rep_sub u v).mono (fun _ h => congrArg (fun z : Plane => z j) h))) he⟩

/-- The common space gives exact masses and exact gradient norms
of these differences already with a degree-six interior rule. -/
theorem Cubic.norms {hm : 0 < m} (hu : Cubic hm u)
    (q : ∀ i, Quadrature ((Tile.mesh hm).elem i) 6) :
    ∃ f, Values (Tile.mesh hm) u 3 f ∧
      (∑ i, (q i).apply (fun z => ‖f i z‖^2))=‖u‖^2 ∧
      (∑ i, (q i).apply (fun z => ‖jacobian (f i) z‖^2))=‖grad box u‖^2 := by
  obtain ⟨f,hf⟩ : ∃ f, Values (Tile.mesh hm) u 3 f :=
    Classical.skolem.mp (Cellwise.represent hu.2)
  have hg := hf.gradient (dir_first _ hu.1)
  exact ⟨f,hf,by simpa only [real_inner_self_eq_norm_sq] using hf.integral hf q (by decide),
    by simpa only [real_inner_self_eq_norm_sq] using hg.integral hg q (by decide)⟩

end CNSAV.Experiment
