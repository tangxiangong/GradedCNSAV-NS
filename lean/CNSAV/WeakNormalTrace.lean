import CNSAV.BoundaryClosure
import CNSAV.NormalTrace

/-! The H(div) trace of a mass field as a functional on H¹ modulo the compact core. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {p z : Scalar Ω} {φ : Plane → ℝ}

/-- The Green pairing for a mass field and its distributional
divergence. It is evaluated on scalar H¹ classes below. -/
noncomputable def boundaryPair (u : Velocity Ω) (q p : Scalar Ω) : ℝ :=
  ⟪u,gradQ Ω p⟫+⟪q,p⟫

/-- The trace pairing is bounded by the product of the H(div) and
scalar H¹ sum norms. -/
theorem boundary_bound (u : Velocity Ω) (q p : Scalar Ω) :
    |boundaryPair u q p| ≤ (‖u‖+‖q‖)*(‖p‖+‖gradQ Ω p‖) := by
  unfold boundaryPair
  apply ((abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _))).trans
  rw [add_mul,mul_add,mul_add]
  exact add_le_add (le_add_of_nonneg_left (by positivity))
    (le_add_of_nonneg_right (by positivity))

/-- Distributional divergence makes the Green pairing vanish for
tests supported strictly inside the physical domain. -/
theorem DivIn.core (h : DivIn Ω.region (rep u) (rep q)) (hp : p ∈ Domain.core Ω ℝ) :
    boundaryPair u q p=0 := by
  obtain ⟨φ,hφ,rfl⟩ := core_rep hp
  rw [boundaryPair,real_inner_comm,real_inner_comm _ q,hφ.pair,h _ hφ.scalar,hφ.gradQ,rep_pair]
  have he := integral_congr_ae (hφ.nabla.representative.mono
    (fun t ht => congrArg (fun v => ⟪v,rep u t⟫) ht))
  rw [he,add_neg_cancel]

/-- The Green value is identical on any two lifts of the same
boundary trace. Equality of the traces means their difference
is an H¹ limit of compactly supported smooth tests. -/
theorem DivIn.boundary_congr (h : DivIn Ω.region (rep u) (rep q)) (hp : ScalarNoSlip (p-z)) :
    boundaryPair u q p=boundaryPair u q z := by
  obtain ⟨v,hv,hm,hg⟩ := hp
  have hc : Tendsto (fun n => boundaryPair u q (v n)) atTop (𝓝 (boundaryPair u q (p-z))) :=
    (tendsto_const_nhds.inner hg).add (tendsto_const_nhds.inner hm)
  have he : boundaryPair u q (p-z)=0 :=
    tendsto_nhds_unique hc (tendsto_const_nhds.congr (fun n => (h.core (hv n)).symm))
  rw [boundaryPair,map_sub,inner_sub_right,inner_sub_right] at he
  unfold boundaryPair
  linarith only [he]

/-- For H(div) velocities this is the zero normal trace on every
boundary test, with no tangential boundary condition. -/
theorem normal_zero_iff : NormalZero u q ↔
    DivIn Ω.region (rep u) (rep q) ∧ ∀ p ∈ scalarFirst Ω false, boundaryPair u q p=0 := by
  refine ⟨fun h => ⟨h.div_in,fun p hp => ?_⟩,fun h p hp => ?_⟩
  · rw [boundaryPair,h _ hp,neg_add_cancel]
  · exact eq_neg_of_add_eq_zero_left (h.2 p hp)

/-- Orthogonality to the scalar gradients is equivalent to zero
distributional divergence and zero normal trace in the Green formula. -/
theorem free_boundary_iff : u ∈ free Ω ↔
    DivIn Ω.region (rep u) (rep (0 : Scalar Ω)) ∧
      ∀ p ∈ scalarFirst Ω false, boundaryPair u 0 p=0 := by
  rw [← normal_zero_iff,free_iff,NormalZero]
  simp

end CNSAV.Domain
