import CNSAV.RTDivergence
import CNSAV.NodalBound
import CNSAV.CubicStream

/-! The RT₁ polynomial degree drops under the solenoidal constraint. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {T : Triangle} {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {φ ψ : Plane → ℝ} {f : Plane → Plane} {r : Fin 2 → Plane → ℝ}

/-- A single RT₁ polynomial before imposing the divergence equation. -/
noncomputable def localRT (r : Fin 2 → Plane → ℝ) (φ : Plane → ℝ) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun j => r j x+x j*φ x)

/-- The RT polynomial has degree at most two. -/
theorem localRT_poly (hr : ∀ j, FEM.Polynomial 1 (r j)) (hφ : FEM.Polynomial 1 φ) :
    PolyField 2 (localRT r φ) :=
  fun j => ((hr j).mono (by decide : 1 ≤ 2)).add ((FEM.Polynomial.coordinate j).mul hφ)

/-- Trace of the two affine component derivatives. -/
noncomputable def affineTrace (r : Fin 2 → Plane → ℝ) :=
  fderiv ℝ (r 0) 0 (axis 0)+fderiv ℝ (r 1) 0 (axis 1)

/-- The linear part of the divergence of x times an affine field
is three times the linear part of that scalar field. -/
theorem localRT_div (hr : ∀ j, FEM.Polynomial 1 (r j)) (hφ : FEM.Polynomial 1 φ)
    (x : Plane) : divPoint (localRT r φ) x=affineTrace r+3*φ x-φ 0 := by
  have h := (localRT_poly hr hφ).smooth
  have he (j : Fin 2) : fderiv ℝ (localRT r φ) x (axis j) j=
      fderiv ℝ (r j) 0 (axis j)+φ x+x j*fderiv ℝ φ x (axis j) := by
    rw [← component_derivative h]
    change fderiv ℝ (fun z => r j z+z j*φ z) x (axis j)=_
    have h₁ := ((hr j).smooth.differentiable (by simp) x).hasFDerivAt
    have h₂ := (hφ.smooth.differentiable (by simp) x).hasFDerivAt
    rw [(h₁.fun_add ((coord_diff j x).fun_mul h₂)).fderiv,affine_derivative (hr j) x 0]
    simp [axis]
    ring
  have hh := affine_difference hφ x x 0
  rw [sub_zero,scalar_direction] at hh
  rw [divPoint,he,he,affineTrace]
  linarith only [hh]

/-- Any solenoidal RT₁ field is piecewise affine on its actual
triangles. Its normal matching is contained in the free-space test. -/
theorem rt_affine (hv : v ∈ free Ω) (shape : RTShape mesh (rep v)) :
    PiecePoly mesh 1 (rep v) := by
  have hz : NormalZero v 0 := by
    intro p hp
    rw [free_iff.mp hv p hp,inner_zero_left,neg_zero]
  intro i
  obtain ⟨φ,hφ,h⟩ := shape i
  choose r hr he using h
  let O := interior (mesh.elem i).cell
  have hh : rep v =ᵐ[volume.restrict O] localRT r φ := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    ext j
    exact hx j
  have hR := (localRT_poly hr hφ).smooth
  have d := (hz.div_in.restrict (mesh.inside i)).congr isOpen_interior hh
  have hd := d.identify (smooth_divergence hR) isOpen_interior (rep_integrable _)
    (quadratic_div (localRT_poly hr hφ)).smooth.continuous
  let c := (φ 0-affineTrace r)/3
  intro j
  refine ⟨_,(hr j).add ((FEM.Polynomial.coordinate j).scale c),?_⟩
  filter_upwards [hd,he j,ae_restrict_of_ae (rep_zero (Ω := Ω) (E := ℝ))]
    with x hx hj h₀
  change rep (0 : Scalar Ω) x=divPoint (localRT r φ) x at hx
  rw [localRT_div hr hφ,h₀] at hx
  change rep v x j=r j x+c*x j
  change rep v x j=r j x+x j*φ x at hj
  have hc : φ x=c := by unfold c; dsimp at hx; linarith only [hx]
  rw [hj,hc,mul_comm (x j)]

end CNSAV.Domain
