import CNSAV.MixedTest
import CNSAV.PolynomialGradient

/-! Integration of the local pressure test and mesh-independent control of its cost in the gradient seminorm. -/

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

/-- The assembled mass bound has no cardinality factor. -/
theorem Pairs.mass (p : Pairs mesh q v) : ‖v‖ ≤ h^2*‖gradQ Ω q‖ :=
  Lp.norm_le_mul_norm_of_ae_le_mul p.cost

/-- Integrating a constant density against the cubic barycentric product
multiplies the mass of that density by the reference mean. -/
theorem constant_density (T : Triangle) (h D : ℝ)
    (he : φ =ᵐ[volume.restrict (interior T.cell)] (fun _ => a))
    (hi : IntegrableOn ψ (interior T.cell))
    (hb : ∀ᵐ x ∂volume.restrict (interior T.cell), T.bubble x*(h^2*φ x) ≤ D*ψ x) :
    (meanBubble*h^2)*(∫ x in interior T.cell, φ x) ≤ D*(∫ x in interior T.cell, ψ x) := by
  have ht : IntegrableOn T.bubble (interior T.cell) :=
    (T.bubble_poly.smooth.continuous.continuousOn.integrableOn_compact T.compact).mono_set
      interior_subset
  have h₁ : ∀ᵐ x ∂volume.restrict (interior T.cell), T.bubble x*(h^2*a) ≤ D*ψ x := by
    filter_upwards [hb,he] with x hm hx
    rwa [hx] at hm
  have h₂ := integral_mono_ae (ht.mul_const (h^2*a)) (hi.const_mul D) h₁
  rw [integral_mul_const,mean_identity,integral_const_mul] at h₂
  rw [integral_congr_ae he,setIntegral_const,smul_eq_mul]
  exact le_trans (le_of_eq (by ring)) h₂

/-- Integration on one physical triangle with the constant gradient
of the affine pressure. -/
theorem Pairs.cell (p : Pairs mesh q v) (hq : AffineScalar mesh q) (i : Fin n) :
    (meanBubble*h^2)*(∫ x in interior (mesh.elem i).cell, ‖gradQ Ω q x‖^2) ≤
      (4*A)^2*(∫ x in interior (mesh.elem i).cell, ⟪gradQ Ω q x,v x⟫) := by
  obtain ⟨g,a,he⟩ := local_data hq i
  have hg := (cell_rep mesh (gradQ Ω q) i).symm.trans he.gradient
  have hv : IntegrableOn (fun x => ⟪gradQ Ω q x,v x⟫) Ω.region :=
    L2.integrable_inner (𝕜 := ℝ) _ _
  exact constant_density (mesh.elem i) h ((4*A)^2) (a := ‖g‖^2)
    (φ := fun x => ‖gradQ Ω q x‖^2)
    (hg.mono fun x eh => congrArg (fun z => ‖z‖^2) eh)
    (hv.mono_set (mesh.inside i)) (p.local_bound i)

/-- Uniform control of the mass of the pressure gradient by the same
discrete test, in either mixed pair. -/
theorem Pairs.energy (p : Pairs mesh q v) (hq : AffineScalar mesh q) :
    meanBubble*(h*‖gradQ Ω q‖)^2 ≤ (4*A)^2*⟪gradQ Ω q,v⟫ := by
  have hi : IntegrableOn (fun z => ‖gradQ Ω q z‖^2) Ω.region := mass_integrable (Lp.memLp _)
  have hj : IntegrableOn (fun z => ⟪gradQ Ω q z,v z⟫) Ω.region := L2.integrable_inner (𝕜 := ℝ) _ _
  rw [mul_pow,← mul_assoc,mass_square,L2.inner_def]
  change (meanBubble*h^2)*(∫ z in Ω.region, ‖gradQ Ω q z‖^2) ≤
    (4*A)^2*(∫ z in Ω.region, ⟪gradQ Ω q z,v z⟫)
  rw [setIntegral_congr_set (open_cells mesh).symm,setIntegral_congr_set (open_cells mesh).symm,
    integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet) mesh.disjoint
      (fun i => hi.mono_set (mesh.inside i)),
    integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet) mesh.disjoint
      (fun i => hj.mono_set (mesh.inside i)),Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => p.cell hq i

/-- The inverse estimate uses only the fixed reference polynomial constant
and the original shape coefficient. -/
theorem Pairs.gradient (p : Pairs mesh q v) (hv : v ∈ dir Ω)
    (hs : VelocityShape mesh e (rep v)) (ref : PolynomialConstant C) :
    ‖grad Ω v‖ ≤ 2*A*C*(h*‖gradQ Ω q‖) := by
  obtain ⟨i,_⟩ := mesh.largest
  have ha := zero_lt_one.trans_le (mesh.shape i).one
  have hc := ref.vector.one
  have h₁ : A ≤ 2*A*C := by nlinarith
  have geom := mesh.geometry h₁ ref le_rfl
  have hi := gradient_inverse geom (dir_first Ω hv) (hs.cubic.mono (by decide))
  apply le_of_mul_le_mul_left _ mesh.pos
  exact (hi.trans (mul_le_mul_of_nonneg_left p.mass (by positivity))).trans_eq (by ring)

end Mixed

end CNSAV.Domain
