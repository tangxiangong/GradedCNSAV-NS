import CNSAV.MassHelmholtz

/-! Physical normalization of scalar pressures. Subtracting the
orthogonal component in the constant subspace leaves every weak
derivative unchanged. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}

/-- Only interior derivatives vanish for the unit scalar on Ω.
The zero-extended constant need not have an L² gradient. -/
theorem constant_gradient (Ω : Polygon) : ScalarGrad false (constantOne Ω) 0 := by
  intro j
  rw [map_zero]
  intro φ hφ
  have h₁ := classical_partial (O := testing Ω false)
    (f := fun _ => (1:ℝ)) contDiff_const (axis j) φ hφ
  have h₂ : (∫ z, φ z*rep (0 : Scalar Ω) z)=0 := by
    rw [← integral_zero Plane ℝ]
    exact integral_congr_ae ((rep_zero (Ω := Ω) (E := ℝ)).mono
      (fun z he => (congrArg (φ z * ·) he).trans (mul_zero _)))
  have h₃ : rep (constantOne Ω) =ᵐ[area Ω] (fun _ => (1:ℝ)) :=
    (rep_ae _).trans (memLp_const (μ := area Ω) (p := 2) (1:ℝ)).coeFn_toLp
  have hd : (∫ z, fderiv ℝ φ z (axis j)*rep (constantOne Ω) z)=
      ∫ z, fderiv ℝ φ z (axis j)*1 := by
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp h₃] with z hz
    by_cases he : z ∈ Ω.region
    · rw [hz he]
    have ha : fderiv ℝ φ z=0 := by
      by_contra hn
      exact he (hφ.2.2 (support_fderiv_subset ℝ hn))
    rw [ha,ContinuousLinearMap.zero_apply,zero_mul,zero_mul]
  rw [h₂,hd]
  simpa using h₁

/-- The scalar pressure space H¹∩L²₀. -/
noncomputable def pressure (Ω : Polygon) : Pressures (Scalar Ω) where
  space := scalarFirst Ω false ⊓ meanZero Ω
  cost p := ‖p‖+‖gradQ Ω p‖
  nonneg _ := by positivity
  zero := by simp

/-- Subtract the projection onto the unit constant. The resulting
pressure is normalized and has the same full interior gradient. -/
theorem normalize {q : Scalar Ω} (hq : q ∈ scalarFirst Ω false) :
    ∃ z ∈ (pressure Ω).space, gradQ Ω z=gradQ Ω q := by
  let C := Submodule.span ℝ {constantOne Ω}
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (C.starProjection_apply_mem q)
  have hh : constantOne Ω ∈ scalarFirst Ω false := ⟨_,constant_gradient Ω⟩
  have hc : C.starProjection q ∈ scalarFirst Ω false := ha ▸ (scalarFirst Ω false).smul_mem a hh
  refine ⟨q-C.starProjection q,⟨(scalarFirst Ω false).sub_mem hq hc,
    C.sub_starProjection_mem_orthogonal q⟩,?_⟩
  have hz : gradQ Ω (constantOne Ω)=0 := (scalarGradient Ω false).eval (constant_gradient Ω)
  rw [map_sub,← ha,map_smul,hz,smul_zero,sub_zero]

/-- Testing against mean-zero H¹ gradients already characterizes
the solenoidal subspace. -/
theorem free_pressure : helm Ω u=u ↔ ∀ q ∈ (pressure Ω).space, ⟪u,gradQ Ω q⟫=0 := by
  rw [helm_fixed,free_iff]
  constructor
  · exact fun h _ hq => h _ hq.1
  · intro h q hq
    obtain ⟨z,hz,he⟩ := normalize hq
    rw [← he,h z hz]

end CNSAV.Domain
