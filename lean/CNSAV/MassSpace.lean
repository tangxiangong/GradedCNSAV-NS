import CNSAV.MixedKernel
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder

/-! Concrete mass, tensor and pressure spaces on the original open
polygon, with zero-extended representatives on all of ℝ². -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}

/-- Planar Lebesgue measure restricted to the open polygon. -/
noncomputable def area (Ω : Polygon) : Measure Plane := volume.restrict Ω.region

/-- Every polygon in the analysis has finite measure by boundedness. -/
instance areaFinite (Ω : Polygon) : IsFiniteMeasure (area Ω) :=
  ⟨by rw [area,Measure.restrict_apply_univ]; exact Ω.bounded.measure_lt_top⟩

/-- The Hilbert mass space for scalar, vector or tensor values. -/
noncomputable abbrev Mass (Ω : Polygon) (E : Type*) [NormedAddCommGroup E] := Lp E 2 (area Ω)

/-- L² velocities, with no prior divergence restriction. -/
noncomputable abbrev Velocity (Ω : Polygon) := Mass Ω Plane

/-- L² scalar fields before pressure normalization. -/
noncomputable abbrev Scalar (Ω : Polygon) := Mass Ω ℝ

/-- The tensor mass space with the Frobenius inner product. -/
noncomputable abbrev MatrixField (Ω : Polygon) := Mass Ω Tensor

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- Extension of the chosen representative by zero. -/
noncomputable def rep (v : Mass Ω E) : Plane → E := Ω.region.indicator v

/-- On the physical domain the extended representative agrees a.e.
with the original equivalence class. -/
theorem rep_ae (v : Mass Ω E) : rep v =ᵐ[area Ω] v := by
  filter_upwards [ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet] with x hx
  exact indicator_of_mem hx _

/-- The representative is integrable
on all of the plane. -/
theorem rep_integrable (v : Mass Ω E) : Integrable (rep v) := by
  have h : IntegrableOn v Ω.region := (Lp.memLp v).integrable (by norm_num)
  exact h.integrable_indicator Ω.isOpen.measurableSet

/-- A.e. linearity of the zero extensions. -/
theorem rep_add (v w : Mass Ω E) : rep (v+w) =ᵐ[volume] rep v+rep w := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp (Lp.coeFn_add v w)] with x hx
  by_cases hu : x ∈ Ω.region
  · simp only [rep,indicator_of_mem hu,Pi.add_apply]
    exact hx hu
  · simp [rep,hu]

/-- A.e. equality for subtraction on the full plane. -/
theorem rep_sub (v w : Mass Ω E) : rep (v-w) =ᵐ[volume] rep v-rep w := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp (Lp.coeFn_sub v w)] with x hx
  by_cases hu : x ∈ Ω.region
  · simp only [rep,indicator_of_mem hu,Pi.sub_apply]
    exact hx hu
  · simp [rep,hu]

/-- Multiplication by real numbers commutes with the extension. -/
theorem rep_smul [NormedSpace ℝ E] (a : ℝ) (v : Mass Ω E) :
    rep (a • v) =ᵐ[volume] a • rep v := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp (Lp.coeFn_smul a v)] with x hx
  by_cases hu : x ∈ Ω.region
  · simp only [rep,indicator_of_mem hu,Pi.smul_apply]
    exact hx hu
  · simp [rep,hu]

/-- Representative of the zero class. -/
theorem rep_zero : rep (0 : Mass Ω E) =ᵐ[volume] 0 := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp
    (Lp.coeFn_zero (E := E) (p := 2) (μ := area Ω))] with x hx
  by_cases hu : x ∈ Ω.region
  · simp only [rep,indicator_of_mem hu,Pi.zero_apply]
    exact hx hu
  · simp [rep,hu]

/-- Equality on the polygon determines the mass vector. -/
theorem rep_ext {u v : Mass Ω E} (he : rep u =ᵐ[area Ω] rep v) : u=v :=
  Lp.ext ((rep_ae _).symm.trans (he.trans (rep_ae _)))

/-- The ambient norm is the whole-plane norm of the zero extension. -/
theorem rep_norm (v : Mass Ω E) : (eLpNorm (rep v) 2 volume).toReal=‖v‖ := by
  rw [rep,eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet,Lp.norm_def]
  rfl

/-- Any continuous linear map of the values acts pointwise on
the zero extensions, including at almost all exterior points. -/
theorem rep_comp [NormedSpace ℝ E] [NormedSpace ℝ F] (L : E →L[ℝ] F) (v : Mass Ω E) :
    rep (L.compLp v) =ᵐ[volume] (fun x => L (rep v x)) := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp (L.coeFn_compLp v)] with x hx
  by_cases hu : x ∈ Ω.region
  · simp only [rep,indicator_of_mem hu]
    exact hx hu
  · simp [rep,hu]

/-- The exact scalar, vector and derivative representatives in
the mixed finite element interface. -/
noncomputable def coordinates (g : Velocity Ω →ₗ[ℝ] MatrixField Ω) :
    Coordinates (Velocity Ω) (Scalar Ω) := ⟨rep,fun z => rep (g z),rep⟩

/-- These representatives are faithful on the open domain and
linear up to null sets on the whole plane. -/
theorem sampled (g : Velocity Ω →ₗ[ℝ] MatrixField Ω) : Sampled Ω (coordinates g) := by
  constructor
  · refine ⟨fun v w j => ?_,fun a v j => ?_,fun v w h => rep_ext ?_⟩
    · exact (rep_add v w).mono (fun _ he => congrArg (fun z : Plane => z j) he)
    · exact (rep_smul a v).mono (fun _ he => congrArg (fun z : Plane => z j) he)
    · filter_upwards [ae_all_iff.mpr h] with x hx
      ext j
      exact hx j
  · exact ⟨fun v w _ => rep_add v w,fun a v _ => rep_smul a v,
      fun _ _ he => rep_ext (he ())⟩

end CNSAV.Domain
