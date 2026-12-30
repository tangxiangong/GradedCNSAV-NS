import CNSAV.OrdinaryPlane
import CNSAV.StripExtension

/-! Boundedness of extension by zero in Hʳ for 0 < r < 1/2, without a trace condition on the input. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
open BoundaryStrip

private theorem rep_energy (hv : v ∈ (sobolev Ω r).low.space) :
    Integrable (differences r (rep v)) ((area Ω).prod (area Ω)) ∧
      interiorEnergy Ω r (rep v) = ‖(jump_graph Plane (area Ω) r).map v‖^2 := by
  have h : v ∈ (fractionalClass Plane (area Ω) r).space := hv
  have hj := (fractional_mem.mp h).ae_eq (jump_congr (rep_ae v).symm r)
  have hi := mass_integrable hj
  refine ⟨hi.congr (Eventually.of_forall (jump_sq _ _)),?_⟩
  rw [interiorEnergy,jump_integral h]
  refine integral_congr_ae ?_
  filter_upwards [jump_congr (rep_ae v) r] with p hp
  rw [← jump_sq,← jump_sq,hp]

private theorem spread_energy (hi : Integrable (differences r (rep v))) :
    spread Ω Plane v ∈ (wholeLow r).space ∧
      ‖(jump_graph Plane volume r).map (spread Ω Plane v)‖^2=seminormSq r (rep v) := by
  have he := differences_congr (spread_ae v) r
  have hf : Integrable (differences r (spread Ω Plane v)) (volume.prod volume) :=
    hi.congr he.symm
  have hm : spread Ω Plane v ∈ (fractionalClass Plane volume r).space := by
    apply fractional_mem.mpr
    refine (memLp_two_iff_integrable_sq_norm
      (jump_measurable r (Lp.stronglyMeasurable _)).aestronglyMeasurable).mpr ?_
    exact hf.congr (Eventually.of_forall fun p => (jump_sq _ _ p).symm)
  exact ⟨hm,(jump_integral hm).trans (integral_congr_ae he)⟩

private theorem norm_step {x y z : ℝ} (hc : 1 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (h : z^2 ≤ C*(x^2+y^2)) : x+z ≤ (1+C)*(x+y) := by
  have hc₀ := zero_le_one.trans hc
  have he : z ≤ C*(x+y) := by
    apply (sq_le_sq₀ hz (by positivity)).mp
    rw [mul_pow]
    exact h.trans (mul_le_mul (by nlinarith only [hc])
      (by nlinarith only [mul_nonneg hx hy]) (by positivity) (by positivity))
  linarith only [hy,he]

/-- A single domain coefficient controls the intrinsic norm of every
zero extension. This is derived independently of the interpolation,
Bessel multiplier and finite element results. -/
theorem zero_extension (Ω : Polygon) (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C, ZeroExtension Ω r C := by
  obtain ⟨C,hc,h⟩ := BoundaryStrip.extension (E := Plane) Ω hr
  refine ⟨1+C,?_⟩
  intro v hv
  obtain ⟨hi,he⟩ := rep_energy hv
  have hf : Measurable (rep v) :=
    (Lp.stronglyMeasurable v).measurable.indicator Ω.isOpen.measurableSet
  obtain ⟨hj,ht⟩ := h (rep v) hf (fun _ hx => indicator_of_notMem hx _)
    (mass_integrable (rep_mem v)) hi
  obtain ⟨hm,hb⟩ := spread_energy hj
  have hv₀ : ‖v‖^2=massSq (rep v) :=
    (congrArg (fun t : ℝ => t^2) (LinearIsometry.norm_map (spread Ω Plane) v).symm).trans
      (l2_square (rep_mem v))
  rw [← hv₀,he,← hb] at ht
  refine ⟨hm,?_⟩
  change ‖spread Ω Plane v‖+‖(jump_graph Plane volume r).map (spread Ω Plane v)‖ ≤
    (1+C)*(‖v‖+‖(jump_graph Plane (area Ω) r).map v‖)
  rw [LinearIsometry.norm_map]
  exact norm_step hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ht

end CNSAV.Domain
