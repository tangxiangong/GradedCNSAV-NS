import CNSAV.PressureHessian
import CNSAV.PressureVertex

/-! Second-order mass approximation of smooth scalar fields on the full conforming triangulation. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {i : Fin n} {ψ : Plane → ℝ}
    {X : Whole ℝ} {G : Whole (Plane →L[ℝ] ℝ)}
namespace AffinePressure

/-- Pointwise scalar error bounded by the three squared vertex remainders. -/
theorem quadratic_point (hx : x ∈ T.cell) (φ : Plane → ℝ) :
    ‖T.interpolate φ x-φ x‖^2 ≤ Vertex.loss T
      (fun z => Taylor.remainder φ (fderiv ℝ φ) z x) := by
  apply scalar_bound hx φ (φ x) (fderiv ℝ φ x) (Vertex.loss_nonneg _ _)
  rintro _ ⟨v,hv,rfl⟩
  have h := Vertex.value T (fun z => Taylor.remainder φ (fderiv ℝ φ) z x) hv
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
    (Real.sq_sqrt (Vertex.loss_nonneg _ _))

/-- Squared error on one open cell, with the classical local Hessian. -/
theorem quadratic_cell (hφ : ContDiff ℝ ∞ φ) (hp : p =ᵐ[area Ω] φ)
    (hq : rep q =ᵐ[area (mesh.elem i).domain] (mesh.elem i).interpolate φ) :
    (∫ x, ‖rep (p-q) x‖^2 ∂area (mesh.elem i).domain) ≤ 3*h^4*
      ∫ x, ‖fderiv ℝ (fderiv ℝ φ) x‖^2 ∂area (mesh.elem i).domain := by
  let T := mesh.elem i
  let L (x z : Plane) := Taylor.remainder φ (fderiv ℝ φ) z x
  let C := ∫ x, ‖fderiv ℝ (fderiv ℝ φ) x‖^2 ∂area T.domain
  have hc : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have h (z : Plane) (hz : z ∈ T.map '' vertices) :
      Integrable (fun x => ‖L x z‖^2) (area T.domain) ∧
        (∫ x, ‖L x z‖^2 ∂area T.domain) ≤ h^4*C := by
    obtain ⟨v,hv,rfl⟩ := hz
    have a := Taylor.smooth hφ (T.vertex_closed hv)
    exact ⟨a.1,a.2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ diam_nonneg (T.diam_domain.le.trans (mesh.diameter i)) 4) hc)⟩
  obtain ⟨hi,hb⟩ := Vertex.integral_loss (q := L) h
  rw [mul_assoc]
  refine (integral_mono_ae (cell_integrable (p-q) mesh i) hi ?_).trans hb
  filter_upwards [ae_restrict_of_ae (rep_sub p q),hq,
    ae_restrict_of_ae_restrict_of_subset (mesh.inside i) ((rep_ae _).trans hp),
    ae_restrict_mem isOpen_interior.measurableSet] with x he hq hx hi
  rw [he,Pi.sub_apply,hq,hx,norm_sub_rev]
  exact quadratic_point (T := T) (interior_subset hi) φ

/-- The smooth scalar mass error summed on the given mesh. No
pressure mean or trace condition is required. -/
theorem quadratic (mesh : Triangulation Ω n h A) (hφ : ContDiff ℝ ∞ φ)
    (hp : p =ᵐ[area Ω] φ) :
    ∃ q, AffineScalar mesh q ∧ ‖p-q‖^2 ≤
      3*h^4*∫ x, ‖fderiv ℝ (fderiv ℝ φ) x‖^2 ∂area Ω := by
  obtain ⟨q,hq,he⟩ := vertex_scalar mesh φ
  have hc := (hφ.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  have hi : Integrable (fun x => ‖fderiv ℝ (fderiv ℝ φ) x‖^2) (area Ω) :=
    area_integrable Ω (((continuous_norm (E := Plane →L[ℝ] Plane →L[ℝ] ℝ)).comp hc).pow 2)
  refine ⟨q,hq,?_⟩
  rw [← cell_masses (mesh := mesh) (u := fun _ => rep (p-q)) (fun _ => EventuallyEq.rfl),
    ← density_sum mesh hi,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => quadratic_cell (mesh := mesh) (i := i) hφ hp (he i)

end AffinePressure

end CNSAV.Domain
