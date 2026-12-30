import CNSAV.DiskCost
import CNSAV.MixedGluing
import CNSAV.VertexSlope

/-! A linear finite element approximant of an arbitrary no-slip field, controlled by the common disk discrepancy. -/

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

/-- Affine interpolation of disk averages, with all exterior hats omitted. -/
theorem averaged_velocity (mesh : Triangulation Ω n h A) (u : Velocity Ω) :
    ∃ v ∈ dir Ω, PiecePoly mesh 1 (rep v) ∧ ∀ i,
      rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
        (mesh.elem i).interpolate (nodal u h) := by
  let data := nodal u h
  obtain ⟨v,hv,he⟩ := glued_velocity mesh (fun i => ((mesh.elem i).interpolate_field data).smooth)
    (mesh.vertexField_eq data) (fun _ hx => mesh.vertexField_zero (fun _ => nodal_zero u h) hx)
  refine ⟨v,hv,?_,he⟩
  intro i j
  exact ⟨_,(mesh.elem i).interpolate_field data j,
    (he i).mono fun _ he => congrArg (fun z : Plane => z j) he⟩

/-- The local estimate on the distance to a constant vector only needs
the three vertex estimates and convexity. -/
theorem affine_distance (hx : x ∈ T.cell) (he : ∀ y ∈ T.map '' vertices, ‖f y-w‖ ≤ M) :
    ‖T.interpolate f x-w‖ ≤ M := by
  have e : T.interpolate f x-w=∑ j, bary T j x • (f (node T j)-w) := by
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib,← expansion,← Finset.sum_smul,partition,one_smul]
  rw [e]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j, bary T j x*M := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_of_nonneg (interval hx j).1]
      exact mul_le_mul_of_nonneg_left (he _ ⟨_,Red.vertex_valid j,rfl⟩) (interval hx j).1
    _ = M := by rw [← Finset.sum_mul,partition,one_mul]

/-- A displacement from an arbitrary constant also controls the derivative
of the interpolant, through its two independent edge increments. -/
theorem affine_gradient (hs : T.Shape h A) (hm : 0 ≤ M) (x : Plane)
    (he : ∀ y ∈ T.map '' vertices, ‖f y-w‖ ≤ M) :
    ‖jacobian (T.interpolate f) x‖^2 ≤ (64*(A/h)^2)*M^2 := by
  refine (Vertex.physical_bound hs _ (by positivity : 0 ≤ 2*M) ?_).trans_eq (by ring)
  intro j
  have h₁ : axis j ∈ vertices := by fin_cases j <;> simp [vertices,axis]
  have h₀ : (0:Plane) ∈ vertices := by simp [vertices]
  change ‖multiply _ (jacobian _ _)‖ ≤ _
  rw [jacobian_action,affine_edge (T.interpolate_field f),T.interpolate_vertex f h₁,
    T.interpolate_vertex f h₀,← sub_sub_sub_cancel_right _ _ w,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (he _ ⟨_,h₁,rfl⟩) (he _ ⟨_,h₀,rfl⟩))

/-- Uniform cellwise control of both the affine value and its physical Jacobian. -/
theorem cell_estimate (hs : T.Shape h A) (hd : diam T.cell ≤ h)
    (hx : x ∈ T.cell) (u : Velocity Ω) :
    ‖T.interpolate (nodal u h) x-rep u x‖^2 ≤ cost u h x ∧
    ‖jacobian (T.interpolate (nodal u h)) x‖^2 ≤ (64*(A/h)^2)*cost u h x := by
  have he (y) (hy : y ∈ T.map '' vertices) : ‖nodal u h y-rep u x‖ ≤ Real.sqrt (cost u h x) :=
    nodal_error u hs.pos ((dist_le_diam_of_mem T.compact.isBounded (Fan.vertex_mem hy) hx).trans hd)
  exact ⟨(pow_le_pow_left₀ (norm_nonneg _) (affine_distance hx he) 2).trans_eq
    (Real.sq_sqrt (cost_nonneg _ _ _)),
    (affine_gradient hs (Real.sqrt_nonneg _) x he).trans_eq (by rw [Real.sq_sqrt (cost_nonneg _ _ _)])⟩

end Mixed

end CNSAV.Domain
