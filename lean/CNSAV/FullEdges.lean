import CNSAV.MixedWeights

/-! Two distinct physical nodes characterize a complete edge independently of the local vertex ordering. -/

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
open scoped Classical
variable {D : Set Plane} {I : Set (Fin n)} {i₁ i₂ i₃ : Fin n} {k₁ k₂ k₃ : Fin 3}

/-- An ordered listing of the distinct endpoints of one physical edge. -/
def Ends (T : Triangle) (x y : Plane) :=
  x ≠ y ∧ x ∈ range (node T) ∧ y ∈ range (node T)

/-- Cells joined along an edge have distinct cell indices. -/
def Joined (mesh : Triangulation Ω n h A) (i j : Fin n) :=
  i ≠ j ∧ ∃ x y, Ends (mesh.elem i) x y ∧ Ends (mesh.elem j) x y

/-- The endpoints can be reversed without changing the edge. -/
theorem Ends.symm (p : Ends T x y) : Ends T y x := ⟨p.1.symm,p.2.2,p.2.1⟩

/-- Both orders of a common edge define the same adjacency. -/
theorem Joined.symm (p : Joined mesh i j) : Joined mesh j i := by
  obtain ⟨h,x,y,hi,hj⟩ := p
  exact ⟨h.symm,x,y,hj,hi⟩

/-- Local indices of two physical endpoints and of the opposite vertex. -/
theorem Ends.indices (p : Ends T x y) :
    ∃ l m k, node T l=x ∧ node T m=y ∧ l ≠ m ∧ k ≠ l ∧ k ≠ m := by
  obtain ⟨he,⟨l,rfl⟩,m,rfl⟩ := p
  obtain ⟨k,hk,hm⟩ := Red.third l m
  exact ⟨l,m,k,rfl,rfl,fun h => he (congrArg _ h),hk,hm⟩

/-- Three different indices exhaust the local numbering. -/
theorem exhaustive (hl : l ≠ m) (hk : r₁ ≠ l) (hm : r₁ ≠ m) (i : Fin 3) :
    i=l ∨ i=m ∨ i=r₁ := by omega

/-- The midpoint is contained in every closed cell with these endpoints. -/
theorem Ends.middle (p : Ends T x y) : (1/2:ℝ) • x+(1/2:ℝ) • y ∈ T.cell := by
  obtain ⟨_,⟨l,rfl⟩,m,rfl⟩ := p
  exact T.convex (node_mem _ _) (node_mem _ _) (by norm_num) (by norm_num) (by norm_num)

end Mixed

end CNSAV.Domain
