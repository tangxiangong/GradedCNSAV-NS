import CNSAV.PolygonSides
import CNSAV.FaceInterior

/-! Invertible affine frames for triangles formed by a polygon side and an arbitrary interior point. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- The two increments from a proposed origin to the ends of the side. -/
noncomputable def edgeMap (c u v : Plane) : Plane →ₗ[ℝ] Plane :=
  ((EuclideanSpace.proj 0).toLinearMap.smulRight (u-c))+
  ((EuclideanSpace.proj 1).toLinearMap.smulRight (v-c))

/-- The columns are combined with the Cartesian coordinates of the argument. -/
theorem edge_apply (c u v x : Plane) :
    edgeMap c u v x=x 0 • (u-c)+x 1 • (v-c) := rfl

/-- A linear relation between the two increments must be zero. Taking
the supporting height first eliminates the sum of the two coefficients. -/
theorem independent (hc : L c < L u) (he : L v=L u) (hn : u ≠ v)
    (hx : edgeMap c u v x=0) : x=0 := by
  rw [edge_apply] at hx
  have hh := congrArg L hx
  rw [map_add,map_smul,map_smul,map_sub,map_sub,he,map_zero,← add_smul,smul_eq_mul] at hh
  have ha := (mul_eq_zero.mp hh).resolve_right (sub_pos.mpr hc).ne'
  have hb : x 1= -x 0 := by linarith only [ha]
  rw [hb,neg_smul,← sub_eq_add_neg,← smul_sub,sub_sub_sub_cancel_right] at hx
  have hz := (smul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr hn)
  rw [← axis_expansion x,hb,hz]
  simp

/-- Every nondegenerate maximal side forms an affine triangle with the
chosen interior point, in the prescribed vertex order. -/
theorem side_frame (h : Side Ω S (segment ℝ u v)) (hc : c ∈ Ω.region) (hn : u ≠ v) :
    ∃ T : Triangle, T.map '' vertices={c,u,v} := by
  obtain ⟨L,d,hh,he⟩ := h.support
  have hu : u ∈ {z ∈ closure Ω.region | L z=d} := he ▸ left_mem_segment ℝ u v
  have hv : v ∈ {z ∈ closure Ω.region | L z=d} := he ▸ right_mem_segment ℝ u v
  have hl := (hh.strict (interior_maximal subset_closure Ω.isOpen hc)).trans_eq hu.2.symm
  have hi : Function.Injective (edgeMap c u v) := by
    intro x y hxy
    exact sub_eq_zero.mp (independent hl (hv.2.trans hu.2.symm) hn
      (by rw [map_sub,hxy,sub_self]))
  let M := (LinearEquiv.ofInjectiveEndo (edgeMap c u v) hi).toContinuousLinearEquiv
  let T : Triangle := ⟨M,c⟩
  have hm (z) : T.map z=edgeMap c u v z+c := rfl
  refine ⟨T,?_⟩
  change T.map '' {0,axis 0,axis 1}=_
  rw [image_insert_eq,image_insert_eq,image_singleton]
  simp [hm,edge_apply,axis]

end Fan

end CNSAV.FEM
