import CNSAV.JumpBounds
import CNSAV.LebesgueNorm

/-! Whole-plane mass fields, zero extension and restriction. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real L² on the entire plane. -/
noncomputable abbrev Whole (E : Type*) [NormedAddCommGroup E] := Lp E 2 (volume : Measure Plane)

variable {v : Mass Ω E} {w : Whole E} {r : ℝ}

omit [NormedSpace ℝ E] in
/-- Zero extension has finite mass. -/
theorem rep_mem (v : Mass Ω E) : MemLp (rep v) 2 volume :=
  (memLp_indicator_iff_restrict Ω.isOpen.measurableSet).mpr (Lp.memLp _)

/-- Linear isometric zero extension from the original polygon. -/
noncomputable def spread (Ω : Polygon) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Mass Ω E →ₗᵢ[ℝ] Whole E where
  toFun z := (rep_mem z).toLp (rep z)
  map_add' v w := Lp.ext ((rep_mem _).coeFn_toLp.trans ((rep_add v w).trans
    (((rep_mem _).coeFn_toLp.add (rep_mem _).coeFn_toLp).symm.trans (Lp.coeFn_add _ _).symm)))
  map_smul' a v := Lp.ext ((rep_mem _).coeFn_toLp.trans ((rep_smul a v).trans (by
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul a _).symm
    filter_upwards [(rep_mem v).coeFn_toLp] with x hx
    exact congrArg (a • ·) hx.symm)))
  norm_map' z := by
    change ‖(rep_mem z).toLp (rep z)‖ = _
    rw [Lp.norm_toLp,rep_norm]

/-- The L² isometry agrees with zero extension almost everywhere. -/
theorem spread_ae (v : Mass Ω E) : spread Ω E v =ᵐ[volume] rep v := (rep_mem v).coeFn_toLp

/-- Zero extension respects every Lebesgue index, including infinity. -/
theorem spread_norm (v : Mass Ω E) (p : ℝ≥0∞) :
    eLpNorm (spread Ω E v) p volume=eLpNorm v p (area Ω) := by
  rw [eLpNorm_congr_ae (spread_ae v),rep,eLpNorm_indicator_eq_eLpNorm_restrict
    Ω.isOpen.measurableSet]
  rfl

omit [NormedSpace ℝ E] in
/-- The restriction of any whole-plane mass function has finite polygon mass. -/
theorem restrict_mem (Ω : Polygon) (w : Whole E) : MemLp w 2 (area Ω) :=
  (Lp.memLp _).mono_measure Measure.restrict_le_self

/-- Restriction as a continuous linear operator on mass classes. -/
noncomputable def localize (Ω : Polygon) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Whole E →L[ℝ] Mass Ω E := by
  let L : Whole E →ₗ[ℝ] Mass Ω E :=
    { toFun := fun z => (restrict_mem Ω z).toLp z
      map_add' := fun a b => Lp.ext ((restrict_mem Ω _).coeFn_toLp.trans
        (EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_add a b))
          (((restrict_mem Ω a).coeFn_toLp.add (restrict_mem Ω b).coeFn_toLp).symm.trans
            (Lp.coeFn_add _ _).symm)))
      map_smul' := fun c a => Lp.ext ((restrict_mem Ω _).coeFn_toLp.trans
        (EventuallyEq.trans (ae_restrict_of_ae (Lp.coeFn_smul c a)) (by
          refine EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
          filter_upwards [(restrict_mem Ω a).coeFn_toLp] with x hx
          exact congrArg (c • ·) hx.symm))) }
  exact L.mkContinuous 1 (fun z => by
    change ‖(restrict_mem Ω z).toLp z‖ ≤ _
    rw [Lp.norm_toLp,one_mul,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp z).2.ne (eLpNorm_mono_measure _ Measure.restrict_le_self))

/-- Restriction is represented by the same function on the domain. -/
theorem localize_ae (Ω : Polygon) (w : Whole E) : localize Ω E w =ᵐ[area Ω] w :=
  (restrict_mem Ω w).coeFn_toLp

/-- Restriction decreases mass. -/
theorem localize_le (Ω : Polygon) (w : Whole E) : ‖localize Ω E w‖ ≤ ‖w‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (localize_ae _ _)]
  exact ENNReal.toReal_mono (Lp.memLp w).2.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-- Restriction is a left inverse of zero extension. -/
theorem localize_spread (v : Mass Ω E) : localize Ω E (spread Ω E v)=v :=
  Lp.ext ((localize_ae Ω _).trans (EventuallyEq.trans (ae_restrict_of_ae (spread_ae v)) (rep_ae v)))

/-- Restriction at arbitrary fractional order with constant one. -/
theorem localize_fractional (Ω : Polygon) (hw : w ∈ (fractionalClass E volume r).space) :
    localize Ω E w ∈ (fractionalClass E (area Ω) r).space ∧
    (fractionalClass E (area Ω) r).size (localize Ω E w) ≤ (fractionalClass E volume r).size w := by
  have h := fractional_mem.mp hw
  rw [← Measure.volume_eq_prod] at h
  obtain ⟨hm,he⟩ := jump_restrict (localize_ae Ω w) h
  rw [fractional_size hw,← Measure.volume_eq_prod]
  exact ⟨hm,add_le_add (localize_le _ _) he⟩

end CNSAV.Domain
