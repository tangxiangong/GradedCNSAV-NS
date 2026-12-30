import CNSAV.TensorProductBound
import CNSAV.WeakLoad

/-! The L¹ stress, its L∞ duality pairing and the weak convection integral on arbitrary mass data. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}

/-- Pointwise outer product with its Frobenius norm bound. -/
noncomputable def outerMap : Plane →L[ℝ] Plane →L[ℝ] Tensor :=
  (LinearMap.mk₂ ℝ outer
    (by intros; ext; simp [outer]; ring) (by intros; ext; simp [outer]; ring)
    (by intros; ext; simp [outer]; ring) (by intros; ext; simp [outer]; ring)).mkContinuous₂
    1 (by intro x y; rw [one_mul]; exact (outer_norm x y).le)

/-- Rank-one stress on two L² velocities, as a continuous bilinear
map to L¹. The advector is the second slot. -/
noncomputable def tensorMass (Ω : Polygon) :
    Velocity Ω →L[ℝ] Velocity Ω →L[ℝ] Lp Tensor 1 (area Ω) :=
  outerMap.holderL (area Ω) 2 2 1

/-- The usual integral pairing with a bounded tensor. -/
noncomputable def tensorPair (Ω : Polygon) :
    Lp Tensor ⊤ (area Ω) →L[ℝ] Lp Tensor 1 (area Ω) →L[ℝ] ℝ :=
  (innerSL ℝ).lpPairing (area Ω) ⊤ 1

/-- The bilinear map agrees almost everywhere with the matrix field. -/
theorem tensorMass_ae (u v : Velocity Ω) :
    tensorMass Ω u v =ᵐ[area Ω] (fun a => outer (u a) (v a)) :=
  outerMap.coeFn_holder (r := 1) u v

/-- Integral representation with a mass-space test gradient whose
essential supremum is finite. -/
theorem tensorPair_integral (hg : g ∈ finiteAt Ω Tensor 0) (F : Lp Tensor 1 (area Ω)) :
    tensorPair Ω (asBounded Ω Tensor g) F=∫ a, ⟪F a,g a⟫ ∂area Ω := by
  rw [tensorPair,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [asBounded_ae hg] with a ha
  change ⟪asBounded Ω Tensor g a,F a⟫=_
  rw [ha,real_inner_comm]

/-- Weak advection of rough velocities is minus the duality
pairing of the tested gradient and the actual L¹ stress. -/
theorem weakLoad_tensor (hz : grad Ω z ∈ finiteAt Ω Tensor 0) (u v : Velocity Ω) :
    weakLoad u v z= -tensorPair Ω (asBounded Ω Tensor (grad Ω z)) (tensorMass Ω v u) := by
  rw [weakLoad,tensorPair_integral hz,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [tensorMass_ae v u,testAction_ae hz u] with a ha hb
  rw [ha,hb,outer_inner]

/-- Strong convergence in both mass slots implies strong convergence
of the stress in L¹ by continuity of the Hölder product. -/
theorem tensorMass_limit {u' v' : ℕ → Velocity Ω}
    (hu : Tendsto u' atTop (𝓝 u)) (hv : Tendsto v' atTop (𝓝 v)) :
    Tendsto (fun i => tensorMass Ω (u' i) (v' i)) atTop (𝓝 (tensorMass Ω u v)) := by
  have hc : Continuous (fun p : Velocity Ω × Velocity Ω => tensorMass Ω p.1 p.2) :=
    ((tensorMass Ω).continuous.comp continuous_fst).clm_apply continuous_snd
  have h := (hc.tendsto (u,v)).comp (hu.prodMk_nhds hv)
  exact h

end CNSAV.Domain
