import CNSAV.VertexInterpolation
import CNSAV.VertexLoss

/-! Pointwise affine precision of the scalar interpolant for arbitrary assigned values. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {i : Fin n} {ψ : Plane → ℝ}
namespace AffinePressure

/-- Compare the interpolant with an arbitrary affine function
specified by value and slope at x. The maximum of the three
absolute vertex errors controls the pointwise error inside. -/
theorem scalar_bound (hx : x ∈ T.cell) (d : Plane → ℝ)
    (a : ℝ) (L : Plane →L[ℝ] ℝ) (hc : 0 ≤ C)
    (hz : ∀ z ∈ T.map '' vertices, ‖d z-a-L (z-x)‖^2 ≤ C) :
    ‖T.interpolate d x-a‖^2 ≤ C := by
  let F z := T.interpolate d z-a-L (z-x)
  let K := {z | ‖F z‖ ≤ Real.sqrt C}
  have h : T.map '' vertices ⊆ K := by
    rintro _ ⟨z,hz',rfl⟩
    apply Real.le_sqrt_of_sq_le
    unfold F
    rw [T.interpolate_vertex d hz']
    exact hz _ ⟨_,hz',rfl⟩
  have hk : Convex ℝ K := by
    intro u hu v hv r s hr hs he
    change ‖F u‖ ≤ _ at hu
    change ‖F v‖ ≤ _ at hv
    change ‖F (r • u+s • v)‖ ≤ _
    have e : F (r • u+s • v)=r • F u+s • F v := by
      unfold F
      rw [T.interpolate_combo d _ _ he,
        show r • u+s • v-x=r • (u-x)+s • (v-x) by
          rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul],
        map_add,map_smul,map_smul]
      simp only [smul_eq_mul]
      linear_combination a * he
    rw [e]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hr,Real.norm_of_nonneg hs]
    exact (add_le_add (mul_le_mul_of_nonneg_left hu hr)
      (mul_le_mul_of_nonneg_left hv hs)).trans_eq (by rw [← add_mul,he,one_mul])
  rw [T.cell_hull] at hx
  have hh : ‖F x‖ ≤ Real.sqrt C := convexHull_min h hk hx
  simpa only [F,sub_self,map_zero,sub_zero,Real.sq_sqrt hc] using
    (pow_le_pow_left₀ (norm_nonneg _) hh 2)

/-- Sum the exact squared masses associated with a measurable
nonnegative density, omitting only the mesh skeleton. -/
theorem density_sum (mesh : Triangulation Ω n h A) (hi : Integrable φ (area Ω)) :
    (∑ i, ∫ x, φ x ∂area (mesh.elem i).domain)=∫ x, φ x ∂area Ω := by
  have h : IntegrableOn φ Ω.region := hi
  change _=∫ x in Ω.region, φ x
  rw [setIntegral_congr_set (open_cells mesh).symm,
    integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet)
      mesh.disjoint (fun i => h.mono_set (mesh.inside i))]
  rfl

end AffinePressure

end CNSAV.Domain
