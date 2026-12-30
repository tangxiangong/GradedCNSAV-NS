import CNSAV.Homotheties

/-! Dilation as a concrete continuous linear map on plane L². -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Change of variables for any strongly measurable integrand.
The equality is used with integrable functions and, in particular,
with the squared mass densities. -/
theorem zoom_integral {f : Plane → E} (c : Plane) (hp : 0 < s) (hf : StronglyMeasurable f) :
    (∫ t, f (zoom c s t))=s⁻¹^2 • ∫ t, f t := by
  rw [← integral_map (zoom_meas c s).aemeasurable hf.aestronglyMeasurable,zoom_map c hp,
    integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _)]

omit [NormedSpace ℝ E] in
/-- Pullback by a positive homothety preserves square integrability. -/
theorem zoom_mem (c : Plane) (hp : 0 < s) (x : Whole E) :
    MemLp (x ∘ zoom c s) 2 volume := by
  apply MemLp.comp_of_map _ (zoom_meas _ _).aemeasurable
  rw [zoom_map c hp]
  exact (Lp.memLp x).smul_measure ENNReal.ofReal_ne_top

omit [NormedSpace ℝ E] in
/-- In dimension two the mass scales by the inverse dilation factor. -/
theorem zoom_mass (c : Plane) (hp : 0 < s) (x : Whole E) :
    ‖(zoom_mem c hp x).toLp _‖=s⁻¹*‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := zoom_integral (f := fun t => ‖x t‖^2) c hp ((Lp.stronglyMeasurable x).norm.pow _)
  have he : ‖x‖^2=∫ t, ‖x t‖^2 := by simpa using l2_square (Lp.memLp x)
  rw [l2_square,mul_pow,he]
  exact h

/-- Pullback by positive factors. Nonpositive factors lie outside
the parameter interval and are assigned the zero operator. -/
noncomputable def scaleAt (c : Plane) (s : ℝ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Whole E →L[ℝ] Whole E := by
  by_cases hp : 0 < s
  · let L : Whole E →ₗ[ℝ] Whole E :=
      { toFun := fun x => (zoom_mem c hp x).toLp _
        map_add' := fun x y => Lp.ext ((zoom_mem c hp _).coeFn_toLp.trans
          (((zoom_quasi c hp).ae_eq (Lp.coeFn_add x y)).trans
            (((zoom_mem c hp x).coeFn_toLp.add (zoom_mem c hp y).coeFn_toLp).symm.trans
              (Lp.coeFn_add _ _).symm)))
        map_smul' := fun a x => Lp.ext ((zoom_mem c hp _).coeFn_toLp.trans
          (((zoom_quasi c hp).ae_eq (Lp.coeFn_smul a x)).trans
            ((((zoom_mem c hp x).coeFn_toLp).symm.const_smul a).trans
              (Lp.coeFn_smul _ _).symm))) }
    exact L.mkContinuous s⁻¹ (fun x => (zoom_mass c hp x).le)
  · exact 0

/-- The scaling map agrees with the indicated mass lift. -/
theorem scaleAt_eq (c : Plane) (hp : 0 < s) (x : Whole E) :
    scaleAt c s E x=(zoom_mem c hp x).toLp _ := by
  unfold scaleAt
  split
  · rfl
  · contradiction

/-- Representative formula for scaling. -/
theorem scaleAt_ae (c : Plane) (hp : 0 < s) (x : Whole E) :
    scaleAt c s E x =ᵐ[volume] x ∘ zoom c s := by
  rw [scaleAt_eq c hp]
  exact (zoom_mem c hp x).coeFn_toLp

/-- Exact mass identity for the scaling operator. -/
theorem scaleAt_norm (c : Plane) (hp : 0 < s) (x : Whole E) :
    ‖scaleAt c s E x‖=s⁻¹*‖x‖ := by rw [scaleAt_eq c hp,zoom_mass c hp]

/-- The essential supremum is unchanged by dilation. -/
theorem scaleAt_sup (c : Plane) (hp : 0 < s) (x : Whole E) :
    eLpNorm (scaleAt c s E x) ⊤ volume=eLpNorm x ⊤ volume := by
  rw [eLpNorm_congr_ae (scaleAt_ae c hp x),
    ← eLpNorm_map_measure (Lp.stronglyMeasurable x).aestronglyMeasurable
      (zoom_meas c s).aemeasurable,zoom_map c hp]
  exact eLpNormEssSup_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)) _

/-- At unit scale the centered change of variables is the identity. -/
theorem scaleAt_one (c : Plane) (x : Whole E) : scaleAt c 1 E x=x := by
  apply Lp.ext
  exact (scaleAt_ae c zero_lt_one x).trans (Eventually.of_forall
    (fun t => by simp [zoom]))

end CNSAV.Domain
