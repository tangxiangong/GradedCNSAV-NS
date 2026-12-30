import CNSAV.NavierStokes

/-! Testing the convection of two L² fields with a bounded
gradient. This extends the integrated-by-parts expression without
differentiating either of the rough velocities. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}

/-- Differentiation of a fixed Lipschitz test in a mass direction,
as a bounded operator on velocities. -/
noncomputable def testAction (z : Velocity Ω) : Velocity Ω →L[ℝ] Velocity Ω :=
  (action.flip.holderL (area Ω) ⊤ 2 2) (asBounded Ω Tensor (grad Ω z))

/-- Pointwise meaning of the operator when the gradient is bounded. -/
theorem testAction_ae (hz : grad Ω z ∈ finiteAt Ω Tensor 0) (u : Velocity Ω) :
    testAction z u =ᵐ[area Ω] (fun a => multiply (u a) (grad Ω z a)) := by
  refine (action.flip.coeFn_holder (r := 2) (asBounded Ω Tensor (grad Ω z)) u).trans ?_
  filter_upwards [asBounded_ae hz] with a ha
  exact congrArg (multiply (u a)) ha

/-- The convection pairing in the counterexample, written in weak
form. The scalar test is the last argument. -/
noncomputable def weakLoad (u v z : Velocity Ω) := -⟪testAction z u,v⟫

/-- Agreement with the original convection operator when the
advecting velocity and the test gradient are bounded. -/
theorem weakLoad_advect (hu : u ∈ bounded Ω) (hz : grad Ω z ∈ finiteAt Ω Tensor 0)
    (v : Velocity Ω) : weakLoad u v z= -⟪advect Ω u z,v⟫ := by
  have he : testAction z u=advect Ω u z :=
    Lp.ext ((testAction_ae hz u).trans (advect_ae hu z).symm)
  rw [weakLoad,he]

/-- Formula on the plane using zero extensions. -/
theorem weakLoad_integral (hz : grad Ω z ∈ finiteAt Ω Tensor 0) (u v : Velocity Ω) :
    weakLoad u v z= -(∫ a, ⟪multiply (rep u a) (rep (grad Ω z) a),rep v a⟫) := by
  rw [weakLoad,rep_pair]
  congr 1
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp (testAction_ae hz u)] with a ha
  by_cases hm : a ∈ Ω.region
  · simp only [rep,indicator_of_mem hm]
    rw [ha hm]
  · simp [rep,hm]

/-- Bound uniform in the two mass fields for each Lipschitz test. -/
theorem weakLoad_bound (hz : grad Ω z ∈ finiteAt Ω Tensor 0) (u v : Velocity Ω) :
    |weakLoad u v z| ≤ ‖u‖*normAt 0 (grad Ω z)*‖v‖ := by
  have he : ‖testAction z u‖ ≤ ‖u‖*normAt 0 (grad Ω z) := by
    rw [Lp.norm_def,eLpNorm_congr_ae (testAction_ae hz u)]
    have h := product_bound (right_mem_Icc.mpr zero_le_one) (finiteAt_iff.mp (finite_one u))
      (finiteAt_iff.mp (show grad Ω z ∈ finiteAt Ω Tensor (1-1) by rwa [sub_self]))
      multiply multiply_bound
    rw [← normAt_one u]
    rw [sub_self] at h
    exact h
  rw [weakLoad,abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

/-- Perturbing both arguments with no derivative of their differences. -/
theorem weakLoad_difference (hz : grad Ω z ∈ finiteAt Ω Tensor 0)
    (u v x y : Velocity Ω) :
    |weakLoad u v z-weakLoad x y z| ≤
      ‖u-x‖*normAt 0 (grad Ω z)*‖v‖+‖x‖*normAt 0 (grad Ω z)*‖v-y‖ := by
  rw [show weakLoad u v z-weakLoad x y z=weakLoad (u-x) v z+weakLoad x (v-y) z by
    simp only [weakLoad,map_sub,inner_sub_left,inner_sub_right]; ring]
  exact (abs_add_le _ _).trans (add_le_add (weakLoad_bound hz _ _) (weakLoad_bound hz _ _))

/-- Simultaneous mass convergence suffices for any fixed test. -/
theorem weakLoad_tendsto {ι : Type*} {l : Filter ι} {a b : ι → Velocity Ω}
    (ha : Tendsto a l (𝓝 u)) (hb : Tendsto b l (𝓝 v)) (z : Velocity Ω) :
    Tendsto (fun i => weakLoad (a i) (b i) z) l (𝓝 (weakLoad u v z)) :=
  ((((testAction z).continuous.tendsto _).comp ha).inner hb).neg

/-- Convection in the strong equation equals the fixed weak test
for a solenoidal advector and no-slip velocities. -/
theorem advect_weak (hd : TraceDensity Ω) (hu : u ∈ bounded Ω) (hp : u ∈ free Ω)
    (hv : v ∈ dir Ω) (hz : z ∈ dir Ω) (hg : grad Ω z ∈ finiteAt Ω Tensor 0) :
    ⟪advect Ω u v,z⟫=weakLoad u v z := by
  rw [weakLoad_advect hu hg,skew hd u hu (helm_fixed.mpr hp) v hv z hz]

end CNSAV.Domain
