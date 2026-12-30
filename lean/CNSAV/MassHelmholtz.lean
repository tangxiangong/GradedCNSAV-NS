import CNSAV.MassPairing

/-! The solenoidal space and its Helmholtz projector in the actual
L² space. Orthogonality to all H¹ gradients imposes weak divergence
zero and the natural zero normal trace. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}

/-- All gradients of ambient H¹ pressures, before normalization. -/
noncomputable def gradients (Ω : Polygon) : Submodule ℝ (Velocity Ω) :=
  (scalarFirst Ω false).map (gradQ Ω)

/-- The solenoidal mass space with zero normal boundary trace. -/
noncomputable def free (Ω : Polygon) := (gradients Ω)ᗮ

/-- The solenoidal mass space is closed and hence complete. -/
instance free_complete (Ω : Polygon) : CompleteSpace (free Ω) :=
  (gradients Ω).isClosed_orthogonal.completeSpace_coe

/-- A closed Hilbert subspace admits the orthogonal projection. -/
instance free_projection (Ω : Polygon) : (free Ω).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The L²-orthogonal projection onto the solenoidal mass space. -/
noncomputable def helm (Ω : Polygon) : Velocity Ω →L[ℝ] Velocity Ω :=
  (free Ω).starProjection

/-- Fixed points are exactly the solenoidal fields. -/
theorem helm_fixed : helm Ω u=u ↔ u ∈ free Ω :=
  Submodule.starProjection_eq_self_iff (K := free Ω)

/-- Symmetry of the continuous Helmholtz projection. -/
theorem helm_symmetric (u v : Velocity Ω) : ⟪helm Ω u,v⟫=⟪u,helm Ω v⟫ :=
  Submodule.inner_starProjection_left_eq_right (free Ω) _ _

/-- Projected velocities have weak divergence zero and no normal flux. -/
theorem helm_mem (u : Velocity Ω) : helm Ω u ∈ free Ω :=
  Submodule.starProjection_apply_mem (free Ω) _

/-- Idempotence of the Helmholtz projection. -/
theorem helm_idem (u : Velocity Ω) : helm Ω (helm Ω u)=helm Ω u :=
  helm_fixed.mpr (helm_mem u)

/-- Full H¹ test characterization of the solenoidal space. -/
theorem free_iff : u ∈ free Ω ↔ ∀ q ∈ scalarFirst Ω false, ⟪u,gradQ Ω q⟫=0 := by
  rw [free,Submodule.mem_orthogonal']
  constructor
  · exact fun h p hp => h _ (Submodule.mem_map_of_mem hp)
  · rintro h _ ⟨p,hp,rfl⟩
    exact h p hp

/-- Ordinary H¹ gradients are annihilated by the projection. -/
theorem helm_gradient (hq : q ∈ scalarFirst Ω false) : helm Ω (gradQ Ω q)=0 :=
  Submodule.starProjection_apply_eq_zero_iff (K := free Ω) |>.mpr
    ((gradients Ω).le_orthogonal_orthogonal (Submodule.mem_map_of_mem hq))

/-- Weak solenoidality implies zero L² divergence when the field
has a no-slip weak gradient. -/
theorem free_div (hu : u ∈ dir Ω) (hp : u ∈ free Ω) : divergence Ω u=0 := by
  apply scalar_separate
  intro φ hφ
  rw [divergence_test hφ hu,real_inner_comm,free_iff.mp hp _ ⟨_,hφ.scalar_grad false⟩,neg_zero]

/-- The concrete mixed forms on the physical subspaces.
The trace estimate is the two-dimensional Frobenius bound. -/
noncomputable def forms (hs : strong Ω ≤ bounded Ω) :
    Forms (fields hs) (helm Ω) (MatrixField Ω) (Scalar Ω) where
  grad := grad Ω
  div := divergence Ω
  norm _ _ := rfl
  trace _ _ := trace_bound _
  zero _ hv hp := free_div hv (helm_fixed.mp hp)

/-- The unit constant as a member of the pressure mass space. -/
noncomputable def constantOne (Ω : Polygon) : Scalar Ω :=
  (memLp_const (μ := area Ω) (p := 2) (1:ℝ)).toLp _

/-- The pressure normalization is orthogonality to constants. -/
noncomputable def meanZero (Ω : Polygon) := (Submodule.span ℝ {constantOne Ω})ᗮ

/-- Pairing with the constant velocity-independent scalar gives
the usual integral on Ω. -/
theorem integral_one (q : Scalar Ω) : ⟪constantOne Ω,q⟫=∫ z, q z ∂area Ω := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(memLp_const (μ := area Ω) (p := 2) (1:ℝ)).coeFn_toLp] with z hz
  change constantOne Ω z=1 at hz
  rw [hz]
  simp

/-- The abstract constant-orthogonality condition is the literal
zero-mean normalization used in the mixed problem. -/
theorem meanZero_iff : q ∈ meanZero Ω ↔ (∫ z, q z ∂area Ω)=0 := by
  rw [meanZero,Submodule.mem_orthogonal_singleton_iff_inner_right,integral_one]

end CNSAV.Domain
