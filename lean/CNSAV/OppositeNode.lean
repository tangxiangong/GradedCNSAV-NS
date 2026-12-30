import CNSAV.FullEdges
import CNSAV.AffineCoordinates
import CNSAV.TriangleDomain

/-! The barycentric coordinate opposite a shared edge. The change of frame is a single nonzero scalar on the entire plane. -/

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

/-- An index opposite the two given endpoints. All other local nodes
are exactly the two endpoints, in either order. -/
def Opposite (T : Triangle) (x y : Plane) (r : Fin 3) :=
  ∃ l m, node T l=x ∧ node T m=y ∧ l ≠ m ∧ r ≠ l ∧ r ≠ m

/-- An edge has a third local node. -/
theorem Ends.opposite (p : Ends T x y) : ∃ r, Opposite T x y r := by
  obtain ⟨l,m,k,h⟩ := p.indices
  exact ⟨k,l,m,h⟩

/-- The opposite coordinate vanishes at both endpoints. -/
theorem Opposite.zero (p : Opposite T x y l) : bary T l x=0 ∧ bary T l y=0 := by
  obtain ⟨i,j,rfl,rfl,_,hi,hj⟩ := p
  simp [bary_node,hi.symm,hj.symm]

/-- The affine coordinate vanishing on the edge is proportional in
the two frames. This statement does not depend on orientation. -/
theorem Opposite.change (p : Opposite T x y l) (q : Opposite U x y m) (z : Plane) :
    bary U m z=bary T l z*bary U m (node T l) := by
  rw [bary_expand T U m,Finset.sum_eq_single l]
  · intro i _ hi
    obtain ⟨j,k,hj,hk,he,ha,hb⟩ := p
    rcases exhaustive he ha hb i with rfl|rfl|h
    · rw [hj,q.zero.1,mul_zero]
    · rw [hk,q.zero.2,mul_zero]
    exact (hi h).elim
  · simp

/-- The two frame changes on this coordinate are reciprocal. -/
theorem Opposite.reciprocal (p : Opposite T x y l) (q : Opposite U x y m) :
    bary T l (node U m)*bary U m (node T l)=1 :=
  (p.change q _).symm.trans (by simp [bary_node])

/-- At the edge midpoint the other two coordinates are strictly
positive. Their positivity persists on a full neighborhood. -/
theorem Opposite.near (p : Opposite T x y l) :
    ∀ᶠ z in 𝓝 ((1/2:ℝ) • x+(1/2:ℝ) • y), ∀ i, i ≠ l → 0 < bary T i z := by
  apply eventually_all.mpr
  intro i
  by_cases hi : i=l
  · exact Eventually.of_forall (fun _ h => (h hi).elim)
  obtain ⟨j,k,rfl,rfl,he,ha,hb⟩ := p
  have h : 0 < bary T i ((1/2:ℝ) • node T j+(1/2:ℝ) • node T k) := by
    rw [← hat_local,T.interpolate_combo _ _ _ (by norm_num),hat_local,hat_local]
    rcases exhaustive he ha hb i with rfl|rfl|h
    · norm_num [bary_node,he.symm]
    · norm_num [bary_node,he]
    exact (hi h).elim
  exact ((bary_cont T i).continuousAt.eventually (lt_mem_nhds h)).mono fun _ hh _ => hh

end Mixed

end CNSAV.Domain
