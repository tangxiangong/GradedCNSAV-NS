import CNSAV.PressureOverlap
import CNSAV.EdgePairing
import CNSAV.MiniTest

/-! Two explicit velocity tests for a piecewise affine pressure and a common pointwise energy estimate. -/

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

/-- The geometric condition used for the tangential edge construction.
MINI has no extra geometric condition. -/
def InteriorRows (mesh : Triangulation Ω n h A) (e : Element) :=
  e=.taylorHood → ∀ i, Fan.InteriorVertex Ω (mesh.elem i)

/-- The edge field represents an actual conforming Taylor–Hood velocity. -/
theorem edge_velocity (mesh : Triangulation Ω n h A) (F : Plane → ℝ) :
    ∃ w ∈ dir Ω, VelocityShape mesh .taylorHood (rep w) ∧ ∀ i,
      rep w =ᵐ[volume.restrict (interior (mesh.elem i).cell)] edgeTest Ω (mesh.elem i) F := by
  obtain ⟨w,hw,he⟩ := glued_velocity mesh (fun i => (edge_poly Ω (mesh.elem i) F).smooth)
    (edges_cell mesh F) (fun _ hx => edges_zero mesh F hx)
  refine ⟨w,hw,?_,he⟩
  intro i j
  exact ⟨_,edge_poly Ω (mesh.elem i) F j,
    (he i).mono fun _ h => congrArg (fun z : Plane => z j) h⟩

/-- Local estimates on the actual L² classes. No pressure value on the
mesh skeleton occurs in either estimate. -/
structure Pairs (mesh : Triangulation Ω n h A) (q : Scalar Ω) (v : Velocity Ω) : Prop where
  /-- Pointwise mass cost. -/
  cost : ∀ᵐ x ∂area Ω, ‖v x‖ ≤ h^2*‖gradQ Ω q x‖
  /-- Directional pairing on a triangle with constant pressure gradient. -/
  local_bound : ∀ i, ∀ᵐ x ∂volume.restrict (interior (mesh.elem i).cell),
    (mesh.elem i).bubble x*(h^2*‖gradQ Ω q x‖^2) ≤ (4*A)^2*⟪gradQ Ω q x,v x⟫

/-- Convert the pointwise estimates on the closed elements to estimates
on mass classes and their cellwise representatives. -/
theorem pair_fields {G : Fin n → Plane} {P : Fin n → Plane → Plane}
    (hg : ∀ i, rep (gradQ Ω q) =ᵐ[volume.restrict (interior (mesh.elem i).cell)] (fun _ => G i))
    (hv : ∀ i, rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] P i)
    (hm : ∀ i, ∀ z ∈ (mesh.elem i).cell, ‖P i z‖ ≤ h^2*‖G i‖)
    (hb : ∀ i, ∀ z ∈ (mesh.elem i).cell, (mesh.elem i).bubble z*(h^2*‖G i‖^2) ≤
      (4*A)^2*⟪G i,P i z⟫) : Pairs mesh q v := by
  refine ⟨cells_ae mesh ?_,?_⟩ <;> intro i <;>
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
      (cell_rep mesh v i).symm.trans (hv i),
      (cell_rep mesh (gradQ Ω q) i).symm.trans (hg i)] with z hz he hf <;> rw [he,hf]
  · exact hm i z (interior_subset hz)
  · exact hb i z (interior_subset hz)

/-- For either admissible element, construct one test satisfying both
bounds. Its sign will be reversed when paired with divergence. -/
theorem test (hq : AffineScalar mesh q) (ha : InteriorRows mesh e) :
    ∃ v ∈ dir Ω, VelocityShape mesh e (rep v) ∧ Pairs mesh q v := by
  cases e with
  | mini =>
    choose g a hg using local_data hq
    obtain ⟨w,hw,hp,he⟩ := mini_velocity mesh g
    exact ⟨w,hw,hp,pair_fields (fun i => (hg i).gradient) he
      (fun _ _ hz => mini_le h _ hz) (fun i _ hz => mini_coercive (mesh.shape i) hz _)⟩
  | taylorHood =>
    obtain ⟨F,g,hg⟩ := continuous_data hq
    obtain ⟨w,hw,hp,he⟩ := edge_velocity mesh F
    exact ⟨w,hw,hp,pair_fields (fun i => (hg i).1) he
      (fun i _ hz => edge_le Ω (hg i).2 (mesh.diameter i) hz)
      (fun i _ hz => edge_coercive (hg i).2 (mesh.shape i) (ha rfl i) hz)⟩

end Mixed

end CNSAV.Domain
