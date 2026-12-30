import CNSAV.PieceDerivative

/-! Physical broken Hessian seminorm on the mixed finite element spaces. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {ι : Type*} [Fintype ι] {z : Mass Ω (EuclideanSpace ℝ ι)}
    {hs : strong Ω ≤ bounded Ω}

/-- A scalar polynomial of degree at most one has constant derivative. -/
theorem affine_derivative {f : Plane → ℝ} (hf : FEM.Polynomial 1 f) (x y : Plane) :
    fderiv ℝ f x=fderiv ℝ f y := by
  have hh := hf.coefficients
  rw [pow_one] at hh
  obtain ⟨⟨c,L⟩,rfl⟩ := hh
  change fderiv ℝ (fun z => c+L.toContinuousLinearMap z) x=
    fderiv ℝ (fun z => c+L.toContinuousLinearMap z) y
  simp only [fderiv_const_add,ContinuousLinearMap.fderiv]

/-- The classical Jacobian is constant for a vector affine field. -/
theorem affine_jacobian {p : Plane → Plane} (hp : PolyField 1 p) (x y : Plane) :
    jacobian p x=jacobian p y := by
  ext ⟨i,j⟩
  rw [jacobian_apply,jacobian_apply,← component_derivative hp.smooth,
    ← component_derivative hp.smooth,affine_derivative (hp i) x y]

/-- The elementwise Hessian vanishes for every H¹ field with
affine restrictions, regardless of the jumps of its gradient. -/
theorem affine_cells (hv : v ∈ first Ω) (hp : PiecePoly mesh 1 (rep v)) :
    CellDerivative mesh (grad Ω v) 0 := by
  intro i
  obtain ⟨p,hp,he⟩ := Cellwise.represent hp i
  have hz : (fun _ : Plane => jacobian p 0) =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
      rep (grad Ω v) :=
    EventuallyEq.trans (Eventually.of_forall (fun x => affine_jacobian hp 0 x))
      (gradient_cell hv hp.smooth he).symm
  have ha := smooth_weak (O := interior (mesh.elem i).cell)
    (f := fun _ => jacobian p 0) contDiff_const
  refine ha.congr hz (EventuallyEq.trans ?_ (ae_restrict_of_ae rep_zero.symm))
  rw [fderiv_fun_const]

/-- The norm of the weak interior derivative of the gradient,
with the operator norm on the last differentiation. -/
noncomputable def brokenHessian (mesh : Triangulation Ω n h A) (v : Velocity Ω) :=
  ‖differential mesh (grad Ω v)‖

/-- Subtracting a piecewise affine field preserves the broken
Hessian seminorm, even with a change of sign. -/
theorem affine_sub (hu : u ∈ first Ω) (hp : PiecePoly mesh 1 (rep u)) (v : Velocity Ω) :
    brokenHessian mesh v=brokenHessian mesh (u-v) := by
  rw [brokenHessian,brokenHessian,map_sub,map_sub,(affine_cells hu hp).value,zero_sub,norm_neg]

/-- The piecewise polynomial tensor of first derivatives has
one more weak derivative on each element, with the inverse bound. -/
theorem polynomial_hessian (geom : Geometry mesh κ C) (hv : v ∈ first Ω)
    (hp : PiecePoly mesh 3 (rep v)) :
    CellDerivative mesh (grad Ω v) (differential mesh (grad Ω v)) ∧
      h*brokenHessian mesh v ≤ A*‖grad Ω v‖ := by
  have h₁ := (polynomial_gradient hv hp).mono (by decide : 3 ≤ 6)
  obtain ⟨b,he,hm,hi⟩ := polynomial_pieces geom geom.reference.tensor h₁
  obtain ⟨hd,hh⟩ := differential_energy he
  refine ⟨hd,?_⟩
  have ht := mesh.pos
  have ha := geom.one
  have hc := geom.reference.tensor.one
  have hA := (show 0 < 2*κ*C by positivity).trans_le geom.inverse
  rw [brokenHessian]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,hh,← hm,Pieces.energy,Pieces.mass,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hi i

end CNSAV.Domain
