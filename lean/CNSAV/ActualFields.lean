import CNSAV.IntegralHolder
import CNSAV.Advection

/-! Realization of the field interface with L² equivalence classes,
weak derivatives, Lebesgue norms and the pointwise advective product. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable (hs : strong Ω ≤ bounded Ω)

/-- Scalar-free field structure on the physical velocity space.
The supplied inclusion is the classical H² embedding into L∞. -/
noncomputable def fields (hs : strong Ω ≤ bounded Ω) : Fields (Velocity Ω) where
  dir := dir Ω
  reg := strong Ω
  bounded := bounded Ω
  grad v := ‖grad Ω v‖
  hess := strongNorm
  lp := normAt
  gp t v := normAt t (grad Ω v)
  gfinite t := (dir Ω) ⊓ (finiteAt Ω Tensor t).comap (grad Ω)
  adv u v := advect Ω u v
  regular := fun _ h => h.1
  finite := hs
  grad_nonneg _ := norm_nonneg _
  hess_nonneg _ := (norm_nonneg _).trans (strong_lower _)
  lp_nonneg := normAt_nonneg
  gp_nonneg _ _ := normAt_nonneg _ _
  grad_sub _ _ _ _ := by rw [map_sub]; exact norm_sub_le _ _
  grad_add _ _ _ _ := by rw [map_add]; exact norm_add_le _ _
  hess_sub u _ v _ := strong_sub u v
  sup_add _ hu _ hv := normAt_add zero_le_one hu hv
  adv_sub _ _ _ _ _ _ := by rw [map_sub,LinearMap.sub_apply]

/-- All norm laws used by the RT interpolation step. -/
theorem lebesgue : Lebesgue (fields hs) where
  smul z _ a := normAt_smul _ z a
  add t ht _ hu _ hv := normAt_add ht.2 (finite_of_sup hu t) (finite_of_sup hv t)
  interpolate _ hu _ ht := normAt_interpolate hu ht
  mass := normAt_one

/-- Correct product on the zero extensions, even on the exterior of Ω. -/
theorem advect_rep (hu : u ∈ bounded Ω) (v : Velocity Ω) :
    rep (advect Ω u v) =ᵐ[volume] (fun z => multiply (rep u z) (rep (grad Ω v) z)) := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp (advect_ae hu v)] with z hz
  by_cases h : z ∈ Ω.region
  · simp only [rep,indicator_of_mem h]
    exact hz h
  · simp only [rep,indicator_of_notMem h]
    exact (map_zero (action 0)).symm

/-- Velocity, pressure and derivatives use the same representatives
as in the definitions of all physical polynomial trial spaces. -/
noncomputable def coords (Ω : Polygon) := coordinates (grad Ω)

/-- All coordinate laws for testing and differentiating on elements. -/
theorem coordinates_spec : CoordinateRules Ω (fields hs) (coords Ω) where
  sub := rep_sub
  derivative _ hu := grad_partial (dir_first _ hu)
  integral v _ i j := coord_integrable (grad Ω v) (i,j)
  adv _ hu v _ i := (advect_rep hu v).mono (fun _ he => congrArg (fun y : Plane => y i) he)

/-- Endpoint Hölder applied at the crucial bounded advector. -/
theorem advect_mass (hu : u ∈ bounded Ω) (v : Velocity Ω) :
    ‖advect Ω u v‖ ≤ normAt 0 u*‖grad Ω v‖ := by
  have ht := advect_bound (v := v) (left_mem_Icc.mpr zero_le_one) hu
    (by rw [sub_zero]; exact finite_one _)
  rwa [sub_zero,normAt_one] at ht

/-- Skewness for a bounded, weakly solenoidal advector in the
no-slip space. Here the advector itself needs only zero normal flux. -/
def SkewLaw (P : Velocity Ω →L[ℝ] Velocity Ω) :=
  ∀ u ∈ bounded Ω, P u=u → ∀ v ∈ dir Ω, ∀ w ∈ dir Ω,
    ⟪advect Ω u v,w⟫= -⟪advect Ω u w,v⟫

/-- Assemble advection from the mass product and a scalar integration
by parts law. Each use of Hölder is for an actual member of its space. -/
theorem advection {P : Velocity Ω →L[ℝ] Velocity Ω} (skew : SkewLaw P) :
    Advection (fields hs) P where
  bilinear := by
    let h : bounded Ω →ₗ[ℝ] dir Ω →ₗ[ℝ] Velocity Ω :=
      LinearMap.mk₂ ℝ (fun u v => advect Ω u.val v.val)
        (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
    exact ⟨h,fun _ _ => rfl⟩
  mass _ hu v _ := advect_mass hu v
  finite _ ht _ hu _ _ hv := advect_bound ⟨ht.1.le,ht.2.le⟩ hu hv.2
  test _ ht _ hu v _ _ hw := advect_test hu v ht (finite_of_sup hw _)
  dual _ ht _ hu _ _ hv _ hw := advect_dual hu ⟨ht.1.le,ht.2.le⟩ hv.2 (finite_of_sup hw _)
  strong _ hu _ _ hv := advect_strong hu hv.2
  skew := skew

end CNSAV.Domain
