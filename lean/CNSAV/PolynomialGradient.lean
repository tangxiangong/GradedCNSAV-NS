import CNSAV.PolynomialSup
import CNSAV.ClassicalTest

/-! Dirichlet inverse estimate and the physical gradient of polynomial data. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {ι : Type*} [Fintype ι] {z : Mass Ω (EuclideanSpace ℝ ι)}
    {hs : strong Ω ≤ bounded Ω}
variable {p : Plane → Plane} {l : Fin n}

/-- The weak gradient agrees on each open cell with the full
Jacobian of any smooth representative there. -/
theorem gradient_cell (hv : v ∈ first Ω) (hp : ContDiff ℝ ∞ p)
    (he : rep v =ᵐ[volume.restrict (interior (mesh.elem l).cell)] p) :
    rep (grad Ω v) =ᵐ[volume.restrict (interior (mesh.elem l).cell)] jacobian p := by
  have h (i j : Fin 2) := (grad_partial hv i j).local_eq (coord_integrable _ _)
    isOpen_interior (mesh.inside l) ((contDiff_piLp _).mp hp i)
    (he.mono (fun _ h => congrArg (fun x : Plane => x i) h))
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
  ext ⟨i,j⟩
  exact (hx i j).trans (component_derivative hp _ _ _)

/-- Compare the two-by-two Frobenius norm with the operator norm
of the classical derivative. -/
theorem jacobian_bound (p : Plane → Plane) (x : Plane) :
    ‖jacobian p x‖^2 ≤ 4*‖fderiv ℝ p x‖^2 := by
  have hi (i j : Fin 2) : ‖jacobian p x (i,j)‖ ≤ ‖fderiv ℝ p x‖ :=
    calc
      _ ≤ ‖fderiv ℝ p x (axis j)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖fderiv ℝ p x‖*‖axis j‖ := (fderiv ℝ p x).le_opNorm _
      _ = _ := by simp [axis]
  rw [EuclideanSpace.norm_sq_eq]
  apply (Finset.sum_le_sum (g := fun _ => ‖fderiv ℝ p x‖^2)
    (fun ⟨i,j⟩ _ => pow_le_pow_left₀ (norm_nonneg _) (hi i j) 2)).trans
  simp

/-- Square integrability of a zero extension on each open element. -/
theorem cell_integrable {E : Type*} [NormedAddCommGroup E] (w : Mass Ω E)
    (mesh : Triangulation Ω n h A) (l : Fin n) :
    IntegrableOn (fun x => ‖rep w x‖^2) (interior (mesh.elem l).cell) := by
  have hi : IntegrableOn (fun x => ‖rep w x‖^2) Ω.region :=
    mass_integrable ((Lp.memLp w).ae_eq (rep_ae w).symm)
  exact hi.mono_set (mesh.inside l)

/-- A single-element inverse estimate in Frobenius norm. -/
theorem gradient_cell_bound (geom : Geometry mesh κ C) (hv : v ∈ first Ω)
    (hp : PolyField 6 p) (he : rep v =ᵐ[volume.restrict (interior (mesh.elem l).cell)] p) :
    h^2*(∫ x in interior (mesh.elem l).cell, ‖rep (grad Ω v) x‖^2) ≤
    A^2*(∫ x in interior (mesh.elem l).cell, ‖rep v x‖^2) := by
  have hj := gradient_cell hv hp.smooth he
  have hi := mass_integrable (compact_mass (mesh.elem l).compact
    (hp.smooth.continuous_fderiv (by simp)))
  have hd := cell_integrable (grad Ω v) mesh l
  have hm := integral_mono_ae hd (hi.const_mul (4:ℝ)) (hj.mono fun x hh => by
    change ‖rep (grad Ω v) x‖^2 ≤ _
    rw [hh]
    exact jacobian_bound _ _)
  rw [integral_const_mul] at hm
  rw [integral_congr_ae (he.mono fun _ h => congrArg (fun y => ‖y‖^2) h)]
  apply (mul_le_mul_of_nonneg_left hm (sq_nonneg h)).trans
  rw [mul_left_comm]
  have h₁ := geom.reference.vector.physical_gradient (geom.shape l) hp
  have h₂ := geom.one
  have h₃ := geom.reference.vector.one
  apply (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [← mul_assoc,show 4*(κ*C)^2=(2*κ*C)^2 by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) geom.inverse _)
    (integral_nonneg fun _ => sq_nonneg _)

/-- Uniform gradient inverse estimate on conforming piecewise
polynomials, before the discrete pressure constraint. -/
theorem gradient_inverse (geom : Geometry mesh κ C) (hv : v ∈ first Ω)
    (hp : PiecePoly mesh 6 (rep v)) : h*‖grad Ω v‖ ≤ A*‖v‖ := by
  have ht := mesh.pos
  have ha := geom.one
  have hc := geom.reference.vector.one
  have hA := (show 0 < 2*κ*C by positivity).trans_le geom.inverse
  have hh (w : Velocity Ω) := cell_masses (mesh := mesh)
    (u := fun _ => rep w) (v := w) (fun _ => EventuallyEq.rfl)
  have hg := cell_masses (mesh := mesh) (u := fun _ => rep (grad Ω v))
    (v := grad Ω v) (fun _ => EventuallyEq.rfl)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,← hg,← hh,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  obtain ⟨p,hp,he⟩ := Cellwise.represent hp l
  exact gradient_cell_bound geom hv hp he

end CNSAV.Domain
