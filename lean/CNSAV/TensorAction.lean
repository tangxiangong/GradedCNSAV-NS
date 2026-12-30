import CNSAV.WeakGradient
import CNSAV.MassHolder

/-! Pointwise action of the gradient matrix and its L² realization.
The algebraic extension of the L∞ inclusion is evaluated only on
its natural domain in all product estimates. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}

/-- Directional derivative in physical coordinates. -/
noncomputable def multiply (x : Plane) (G : Tensor) : Plane :=
  WithLp.toLp 2 (fun i => x 0*G (i,0)+x 1*G (i,1))

/-- Coordinates of the pointwise action. -/
@[simp] theorem multiply_apply (x : Plane) (G : Tensor) (i : Fin 2) :
    multiply x G i=x 0*G (i,0)+x 1*G (i,1) := rfl

/-- Euclidean Cauchy–Schwarz for each row of the matrix. -/
theorem multiply_bound (x : Plane) (G : Tensor) : ‖multiply x G‖ ≤ ‖x‖*‖G‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,multiply_apply,Real.norm_eq_abs,sq_abs]
  nlinarith only [sq_nonneg (x 0*G (0,1)-x 1*G (0,0)),sq_nonneg (x 0*G (1,1)-x 1*G (1,0))]

/-- The continuous bilinear matrix action used by mathlib Hölder. -/
noncomputable def action : Plane →L[ℝ] Tensor →L[ℝ] Plane :=
  (LinearMap.mk₂ ℝ multiply
    (by intros; ext; simp [multiply]; ring) (by intros; ext; simp [multiply]; ring)
    (by intros; ext; simp [multiply]; ring) (by intros; ext; simp [multiply]; ring)).mkContinuous₂
    1 (by intro x G; simpa using multiply_bound x G)

/-- The L∞ subspace of the velocity mass space. -/
noncomputable def bounded (Ω : Polygon) := finiteAt Ω Plane 0

section Inclusion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded mass vector can be viewed as a member of L∞ without
changing its equivalence class. -/
theorem sup_mem {v : Mass Ω E} (hv : v ∈ finiteAt Ω E 0) : MemLp v ⊤ (area Ω) := by
  rwa [finiteAt_iff,index_zero] at hv

/-- Linear inclusion of the essentially bounded subspace into L∞. -/
noncomputable def inclusion (Ω : Polygon) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    finiteAt Ω E 0 →ₗ[ℝ] Lp E ⊤ (area Ω) where
  toFun u := (sup_mem u.prop).toLp u.val
  map_add' u v := by
    apply Lp.ext
    apply MemLp.coeFn_toLp _ |>.trans
    apply EventuallyEq.trans _ (Lp.coeFn_add _ _).symm
    exact (Lp.coeFn_add u.val v.val).trans
      (EventuallyEq.add (MemLp.coeFn_toLp _).symm (MemLp.coeFn_toLp _).symm)
  map_smul' c v := by
    apply Lp.ext
    apply MemLp.coeFn_toLp _ |>.trans
    apply EventuallyEq.trans _ (Lp.coeFn_smul c _).symm
    exact (Lp.coeFn_smul c v.val).trans ((MemLp.coeFn_toLp _).symm.const_smul c)

/-- Total linear representative agreeing with the inclusion on L∞. -/
noncomputable def asBounded (Ω : Polygon) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (inclusion Ω E).exists_extend.choose

/-- The total representative is evaluated only at a bounded field. -/
theorem asBounded_ae {v : Mass Ω E} (hv : v ∈ finiteAt Ω E 0) :
    asBounded Ω E v =ᵐ[area Ω] v := by
  have he : asBounded Ω E v=inclusion Ω E ⟨v,hv⟩ :=
    LinearMap.congr_fun (inclusion Ω E).exists_extend.choose_spec ⟨v,hv⟩
  rw [he]
  exact MemLp.coeFn_toLp (sup_mem hv)

end Inclusion

/-- Advection evaluated on a bounded velocity and a mass gradient,
with the latter supplied by the interior weak derivative. -/
noncomputable def advect (Ω : Polygon) :
    Velocity Ω →ₗ[ℝ] Velocity Ω →ₗ[ℝ] Velocity Ω :=
  let b := action.holderL (area Ω) ⊤ 2 2
  LinearMap.mk₂ ℝ (fun v w => b (asBounded Ω Plane v) (grad Ω w))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- Advection is the ordinary product of representatives a.e. -/
theorem advect_ae (hu : u ∈ bounded Ω) (v : Velocity Ω) :
    advect Ω u v =ᵐ[area Ω] (fun z => multiply (u z) (grad Ω v z)) := by
  have he := action.coeFn_holder (r := 2) (asBounded Ω Plane u) (grad Ω v)
  refine he.trans ?_
  filter_upwards [asBounded_ae hu] with z hz
  exact congrArg (fun x => multiply x (grad Ω v z)) hz

/-- Hölder at any complementary pair, including a bounded gradient. -/
theorem advect_bound {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hu : u ∈ bounded Ω)
    (hv : grad Ω v ∈ finiteAt Ω Tensor (1-t)) :
    ‖advect Ω u v‖ ≤ normAt t u*normAt (1-t) (grad Ω v) := by
  rw [Lp.norm_def,eLpNorm_congr_ae (advect_ae hu v)]
  exact product_bound ht (finiteAt_iff.mp (finite_of_sup hu t)) (finiteAt_iff.mp hv)
    multiply multiply_bound

end CNSAV.Domain
