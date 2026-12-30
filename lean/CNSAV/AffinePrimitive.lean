import CNSAV.SolenoidalAffine
import CNSAV.ReferenceGeometry
import CNSAV.Directional

/-! Local integration of a divergence-free affine vector polynomial. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {T : Triangle} {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {φ ψ : Plane → ℝ} {f : Plane → Plane} {r : Fin 2 → Plane → ℝ}

/-- The scalar quadratic with the indicated five nonconstant
coefficients, using the counterclockwise convention for the curl. -/
noncomputable def quadratic (a b c d e : ℝ) (x : Plane) :=
  d*x 0-a*x 1+e/2*(x 0*x 0)-b*(x 0*x 1)-c/2*(x 1*x 1)

/-- The explicit scalar primitive belongs to total degree two. -/
theorem quadratic_poly (a b c d e : ℝ) : FEM.Polynomial 2 (quadratic a b c d e) := by
  have x := FEM.Polynomial.coordinate 0
  have y := FEM.Polynomial.coordinate 1
  exact (((((x.scale d).sub (y.scale a)).mono (by decide : 1 ≤ 2)).add
    ((x.mul x).scale (e/2))).sub ((x.mul y).scale b)).sub ((y.mul y).scale (c/2))

/-- Gradient of the primitive. The trace condition determines the
missing sixth affine coefficient. -/
theorem quadratic_gradient (a b c d e : ℝ) (x : Plane) :
    fderiv ℝ (quadratic a b c d e) x (axis 0)=d+e*x 0-b*x 1 ∧
    fderiv ℝ (quadratic a b c d e) x (axis 1)= -(a+b*x 0+c*x 1) := by
  have h := coord_diff 0 x
  have g := coord_diff 1 x
  have he := (((((h.const_mul d).fun_sub (g.const_mul a)).fun_add
    ((h.fun_mul h).const_mul (e/2))).fun_sub ((h.fun_mul g).const_mul b)).fun_sub
      ((g.fun_mul g).const_mul (c/2))).fderiv
  unfold quadratic
  rw [he]
  simp [axis,EuclideanSpace.single_apply]
  constructor <;> ring

/-- Divergence of an affine representative at the origin, deduced
from the weak free-space condition on one nondegenerate triangle. -/
theorem affine_zero_trace (hv : v ∈ free Ω) (hu : interior T.cell ⊆ Ω.region)
    (hf : PolyField 1 f) (he : rep v =ᵐ[volume.restrict (interior T.cell)] f) :
    divPoint f 0=0 := by
  have hz : NormalZero v 0 := by
    intro p hp
    rw [free_iff.mp hv p hp,inner_zero_left,neg_zero]
  have d := (hz.div_in.restrict hu).congr isOpen_interior he
  have hc := (quadratic_div (f := f) (fun j => (hf j).mono (by decide))).smooth.continuous
  have hd := d.identify (smooth_divergence hf.smooth) isOpen_interior (rep_integrable _) hc
  have ht : divPoint f =ᵐ[volume.restrict (interior T.cell)] (fun _ => (0:ℝ)) :=
    hd.symm.trans (ae_restrict_of_ae (rep_zero (Ω := Ω) (E := ℝ)))
  obtain ⟨x,hx⟩ := T.open_nonempty
  have h : divPoint f x=0 :=
    Measure.eqOn_open_of_ae_eq ht isOpen_interior hc.continuousOn continuous_const.continuousOn hx
  simp only [divPoint,← component_derivative hf.smooth] at h ⊢
  rwa [affine_derivative (hf 0) x 0,affine_derivative (hf 1) x 0] at h

/-- A divergence-free affine polynomial has a global polynomial
primitive whose rotated gradient recovers the given vector. -/
theorem affine_primitive (hf : PolyField 1 f) (ht : divPoint f 0=0) :
    ∃ p, FEM.Polynomial 2 p ∧ ∀ x, fderiv ℝ p x (axis 0)=f x 1 ∧
      fderiv ℝ p x (axis 1)= -f x 0 := by
  let c (i j : Fin 2) := fderiv ℝ (fun z => f z i) 0 (axis j)
  have he (i : Fin 2) (x : Plane) : x 0*c i 0+x 1*c i 1=f x i-f 0 i := by
    have h := affine_difference (hf i) 0 x 0
    rwa [sub_zero,scalar_direction] at h
  simp only [divPoint,← component_derivative hf.smooth] at ht
  change c 0 0+c 1 1=0 at ht
  refine ⟨_,quadratic_poly (f 0 0) (c 0 0) (c 0 1) (f 0 1) (c 1 0),fun x => ?_⟩
  obtain ⟨h₁,h₂⟩ := quadratic_gradient (f 0 0) (c 0 0) (c 0 1) (f 0 1) (c 1 0) x
  rw [h₁,h₂]
  constructor
  · linarith only [he 1 x,congrArg (x 1 * ·) ht]
  · linarith only [he 0 x]

end CNSAV.Domain
