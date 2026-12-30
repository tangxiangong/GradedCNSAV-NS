import CNSAV.MixedWeights
import CNSAV.Directional

/-! Affine changes of barycentric coordinates across physical triangles, including outside the elements. -/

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

/-- Each physical barycentric coordinate is continuous on the plane. -/
theorem bary_cont (T : Triangle) (l : Fin 3) : Continuous (bary T l) := by
  rw [show bary T l=T.interpolate (hat (node T l)) from (funext (hat_local T l)).symm]
  exact (T.interpolate_scalar _).smooth.continuous

/-- Evaluation of an affine coordinate at an indexed node. -/
theorem bary_node (T : Triangle) (l m : Fin 3) :
    bary T l (node T m)=if m=l then 1 else 0 := by
  rw [← hat_local]
  change T.interpolate _ (T.map (Red.vertex m))=_
  rw [T.interpolate_vertex _ (Red.vertex_valid m)]
  change hat (node T l) (node T m)=_
  simp [hat,(node_inj T).eq_iff]

/-- The closed half-plane test on all three indexed faces. -/
theorem cell_iff (T : Triangle) (x : Plane) : x ∈ T.cell ↔ ∀ j, 0 ≤ bary T j x := by
  refine ⟨fun hx j => (interval hx j).1,?_⟩
  obtain ⟨y,rfl⟩ := T.bijective.2 x
  intro h
  refine ⟨y,(reference_iff _).mpr ?_,rfl⟩
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  norm_num [bary,Triangle.coordinate,Triangle.map] at h₀ h₁ h₂
  exact ⟨h₁,h₂,by linarith⟩

/-- Strict affine inequalities imply membership of the open element. -/
theorem strict_cell (h : ∀ j, 0 < bary T j x) : x ∈ interior T.cell := by
  apply mem_interior_iff_mem_nhds.mpr
  have e : ∀ᶠ y in 𝓝 x, ∀ j, 0 < bary T j y :=
    eventually_all.mpr fun j => (bary_cont T j).continuousAt.eventually (lt_mem_nhds (h j))
  exact e.mono fun y hy => (cell_iff _ _).mpr fun j => (hy j).le

/-- Affine reproduction can be used at points outside the triangle.
This gives the relative signs of adjacent half-plane tests. -/
theorem affine_reproduce (T : Triangle) (f : Plane → E) (L : Plane →L[ℝ] E)
    (h : ∀ x y, f x-f y=L (x-y)) (x : Plane) : T.interpolate f x=f x := by
  obtain ⟨z,rfl⟩ := T.bijective.2 x
  rw [Triangle.interpolate,← eq_sub_iff_add_eq',h]
  simp only [Triangle.vertexSlope,ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    h,Triangle.map,add_sub_cancel_right,ContinuousLinearEquiv.symm_apply_apply,← map_smul,← map_add]
  exact congrArg (fun v => L (T.frame v)) (axis_expansion z)

/-- Each barycentric function of a second triangle expands exactly
in the first triangle's coordinates. -/
theorem bary_expand (T U : Triangle) (l : Fin 3) (x : Plane) :
    bary U l x=∑ j, bary T j x*bary U l (node T j) := by
  have h : ∀ x y, bary U l x-bary U l y=U.vertexSlope (hat (node U l)) (x-y) := by
    intro x y
    rw [← hat_local,← hat_local,Triangle.interpolate,Triangle.interpolate,
      add_sub_add_left_eq_sub,← map_sub,sub_sub_sub_cancel_right]
  simpa only [expansion,smul_eq_mul] using
    (affine_reproduce T (bary U l) _ h x).symm

end Mixed

end CNSAV.Domain
