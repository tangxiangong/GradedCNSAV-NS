import CNSAV.WeakParts

/-! Green's formula for no-slip H² velocities. Its right-hand
side is the actual negative vector Laplacian with an explicit L² bound. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}

/-- Orthogonal column extraction is contractive in Frobenius norm. -/
theorem column_bound (j : Fin 2) (G : Tensor) : ‖columnMap j G‖ ≤ ‖G‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  exact Finset.sum_le_sum (fun i _ => Finset.single_le_sum
    (f := fun j => ‖G (i,j)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

/-- Each partial derivative is bounded by the full gradient in mass. -/
theorem derivative_bound (j : Fin 2) (v : Velocity Ω) : ‖derivative Ω j v‖ ≤ ‖grad Ω v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(columnMap j).coeFn_compLp (grad Ω v)] with z hz
  exact le_trans (le_of_eq (congrArg Norm.norm hz)) (column_bound _ _)

/-- Vector Laplacian on the strong domain. -/
noncomputable def laplace (Ω : Polygon) : Velocity Ω →ₗ[ℝ] Velocity Ω :=
  (derivative Ω 0).comp (derivative Ω 0)+(derivative Ω 1).comp (derivative Ω 1)

/-- The strong sum norm dominates the mass of the Laplacian. -/
theorem laplace_bound (u : Velocity Ω) : ‖laplace Ω u‖ ≤ strongNorm u := by
  rw [laplace,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply]
  have hh := (norm_add_le _ _).trans
    (add_le_add (derivative_bound 0 (derivative Ω 0 u))
      (derivative_bound 1 (derivative Ω 1 u)))
  exact hh.trans (by unfold strongNorm firstNorm; linarith [norm_nonneg u,norm_nonneg (grad Ω u)])

/-- One entry of the twice differentiated velocity, using
integration by parts in the same direction. -/
theorem second_parts (hd : TraceDensity Ω) (hu : u ∈ strong Ω) (hv : v ∈ dir Ω)
    (i j : Fin 2) :
    ⟪coord Ω i v,coord Ω i (derivative Ω j (derivative Ω j u))⟫=
      -⟪coord Ω (i,j) (grad Ω v),coord Ω (i,j) (grad Ω u)⟫ := by
  have h := (grad_spec (strong_derivative hu j) i j).weak hd hv i
  simp only [derivative,LinearMap.comp_apply,coord_column] at h ⊢
  exact h

/-- Green identity with arbitrary no-slip test and no divergence
assumption on either variable. -/
theorem laplace_parts (hd : TraceDensity Ω) (hu : u ∈ strong Ω) (hv : v ∈ dir Ω) :
    ⟪grad Ω u,grad Ω v⟫=⟪-laplace Ω u,v⟫ := by
  rw [real_inner_comm,real_inner_comm v,inner_neg_right,laplace,LinearMap.add_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,inner_add_right,
    component_pair (grad Ω v),component_pair v,component_pair v,
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,second_parts hd hu hv]
  ring

/-- Zero-pressure Green input of the projection theorem,
derived from the distributional definition of both gradients. -/
theorem green (hs : strong Ω ≤ bounded Ω) (hd : TraceDensity Ω) {A : ℝ} (ha : 1 ≤ A) :
    Green (forms hs) A := by
  intro u hu
  refine ⟨-laplace Ω u,fun v hv => ?_,?_⟩
  · rw [inner_zero_left,add_zero]
    exact laplace_parts hd hu hv
  · rw [norm_neg]
    exact (laplace_bound u).trans (le_mul_of_one_le_left ((fields hs).hess_nonneg u) ha)

end CNSAV.Domain
