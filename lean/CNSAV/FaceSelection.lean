import CNSAV.InterfacePatch
import CNSAV.TwoDirections

/-! Choose an observed edge for each pressure gradient. The cell being tested may touch the boundary along two of its edges. -/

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
variable {G : Fin n → Plane} {p₁ p₂ : Plane} {R P : ℝ}

/-- A common recovery factor for the middle cell and the neighboring
cell. Neither term depends on the mesh width or number of cells. -/
noncomputable def recovery (A : ℝ) :=
  middleCost A+(1+AffinePressure.disk*middleCost A)/minMoment A

/-- The common factor is positive. -/
theorem recovery_pos (ha : 1 ≤ A) : 0 < recovery A := by
  have hm := middleCost_pos ha
  have hd := disk_positive
  have hs := minMoment_pos ha
  unfold recovery
  positivity

/-- The vector obtained by testing both pressure gradients with
the common scalar quadratic shape. -/
noncomputable def Interface.reading (a : Interface mesh i) (G : Fin n → Plane) :=
  momentVector (mesh.elem a.left) (mesh.elem a.right) (G a.left) (G a.right) a.start a.stop

/-- If a pair of nearby moment vectors is bounded by R, the same
bound controls the original cell up to a fixed shape factor. -/
theorem neighbor_control (G : Fin n → Plane) (hij : i=j ∨ i=i₁)
    (p : Ends (mesh.elem j) x y) (q : Ends (mesh.elem i₁) x y)
    (he : ‖momentVector (mesh.elem j) (mesh.elem i₁) (G j) (G i₁) x y‖ ≤ R)
    (hc : h^2*‖G j‖ ≤ middleCost A*R) :
    h^2*‖G i‖ ≤ recovery A*R := by
  have hr := (norm_nonneg _).trans he
  have ha := (mesh.shape j).one
  have hm := middleCost_pos ha
  have hd := disk_positive
  have hs := minMoment_pos ha
  rw [recovery,add_mul]
  rcases hij with rfl|rfl
  · exact hc.trans (le_add_of_nonneg_right (by positivity))
  apply (across_edge p q (mesh.shape j) (mesh.shape i) (mesh.diameter j) he hc).trans
  exact (le_of_eq (by ring)).trans (le_add_of_nonneg_left (by positivity))

/-- Every cell can be controlled by a single observed edge on the
two-ring patch. Choosing the larger of the two measurements accounts
for the case where the desired edge is opposite the corner cell. -/
theorem select_interface (mesh : Triangulation Ω n h A) (hn : 3 ≤ n)
    (hg : ∀ k, Along (mesh.elem k) F (G k)) (i : Fin n) :
    ∃ a : Interface mesh i, h^2*‖G i‖ ≤ recovery A*‖a.reading G‖ := by
  obtain ⟨j,k,t,p,q,he,hij⟩ := two_neighbors mesh hn i
  obtain ⟨l,hl⟩ := p.face
  obtain ⟨m,hm⟩ := q.face
  have hlm : l ≠ m := fun e => he (hm.unique (e ▸ hl) q.1 p.1)
  obtain ⟨r,hr,hr'⟩ := Red.third l m
  have hb := hl.ends hlm.symm hr hr'.symm
  have hc := hm.ends hlm hr' hr.symm
  have ha : i ∈ ringCells mesh j := by
    rw [ring_iff]
    rcases hij with h|h
    · exact Or.inl h
    · rw [h]
      exact Or.inr p
  let a : Interface mesh i := ⟨j,k,ha,p.1,_,_,⟨hb.1,⟨_,rfl⟩,_,rfl⟩,hb⟩
  let b : Interface mesh i := ⟨j,t,ha,q.1,_,_,⟨hc.1,⟨_,rfl⟩,_,rfl⟩,hc⟩
  have key (R : ℝ) (hu : ‖a.reading G‖ ≤ R) (hv : ‖b.reading G‖ ≤ R) :
      h^2*‖G i‖ ≤ recovery A*R :=
    neighbor_control G hij a.first a.second hu
      (middle_control hg hr'.symm hr.symm hlm hb hc hu hv)
  rcases le_total ‖a.reading G‖ ‖b.reading G‖ with h|h
  · exact ⟨b,key _ h le_rfl⟩
  exact ⟨a,key _ le_rfl h⟩

end Mixed

end CNSAV.Domain
