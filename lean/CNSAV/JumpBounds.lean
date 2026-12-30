import CNSAV.FractionalDifference
import CNSAV.CellMeasure

/-! Restriction and contractions of the actual fractional norms. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} {μ : Measure Plane}
    {f g : Plane → E} {v w : Lp E 2 μ}
variable [SFinite μ]

omit [SFinite μ] in
/-- The jump operator respects mass equivalence classes. -/
theorem jump_congr (h : f =ᵐ[μ] g) (r : ℝ) : jump r f =ᵐ[μ.prod μ] jump r g := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,Measure.quasiMeasurePreserving_snd.ae h]
    with p hx hy
  exact congrArg₂ (fun a b : E => (Real.sqrt (‖p.1-p.2‖^(2+2*r)))⁻¹ • (a-b)) hx hy

/-- The squared jump mass as an ordinary double integral. -/
theorem jump_integral (hv : v ∈ (fractionalClass E μ r).space) :
    ‖(jump_graph E μ r).map v‖^2=∫ p, differences r v p ∂μ.prod μ := by
  have h := fractional_mem.mp hv
  rw [(jump_graph E μ r).eval h.coeFn_toLp,l2_square h]
  exact integral_congr_ae (Eventually.of_forall (jump_sq _ _))

/-- A pointwise linear contraction does not increase either term
of the fractional norm. -/
theorem fractional_contract (L : E →L[ℝ] F) (hL : ∀ z, ‖L z‖ ≤ ‖z‖)
    (hv : v ∈ (fractionalClass E μ r).space) :
    L.compLp v ∈ (fractionalClass F μ r).space ∧
    (fractionalClass F μ r).size (L.compLp v) ≤ (fractionalClass E μ r).size v := by
  have h : ∀ᵐ p ∂μ.prod μ, ‖jump r (L.compLp v) p‖ ≤ ‖jump r v p‖ := by
    filter_upwards [jump_congr (L.coeFn_compLp' v) r] with p hp
    rw [hp]
    simpa only [jump,map_smul,map_sub] using hL (jump r v p)
  have hj := fractional_mem.mp hv
  have hm := fractional_mem.mpr (hj.of_le
    (jump_measurable _ (Lp.stronglyMeasurable (L.compLp v))).aestronglyMeasurable h)
  refine ⟨hm,?_⟩
  rw [fractional_size hv,fractional_size hm]
  refine add_le_add ?_ (ENNReal.toReal_mono hj.2.ne (eLpNorm_mono_ae h))
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [L.coeFn_compLp v] with x he
  exact le_trans (le_of_eq (congrArg Norm.norm he)) (hL _)

/-- Restriction of a whole-plane fractional representative to
both points in the polygon. The jump estimate has constant one. -/
theorem jump_restrict {u : Mass Ω E} (he : u =ᵐ[area Ω] f)
    (h : MemLp (jump r f) 2 volume) :
    u ∈ (fractionalClass E (area Ω) r).space ∧
    ‖(jump_graph E (area Ω) r).map u‖ ≤ (eLpNorm (jump r f) 2 volume).toReal := by
  have hm : (area Ω).prod (area Ω) ≤ volume := by
    rw [area,Measure.prod_restrict,Measure.volume_eq_prod]
    exact Measure.restrict_le_self
  have hu := (h.mono_measure hm).ae_eq (jump_congr he r).symm
  refine ⟨fractional_mem.mpr hu,?_⟩
  rw [(jump_graph E (area Ω) r).eval hu.coeFn_toLp,Lp.norm_toLp,
    eLpNorm_congr_ae (jump_congr he r)]
  exact ENNReal.toReal_mono h.2.ne (eLpNorm_mono_measure _ hm)

/-- Passage from the two-point integral of a zero extension to
the physical fractional space and a bound on its jump term. -/
theorem fractional_restrict {u : Mass Ω E} (h : Integrable (differences r (rep u))) :
    u ∈ (fractionalClass E (area Ω) r).space ∧
    ‖(jump_graph E (area Ω) r).map u‖^2 ≤ seminormSq r (rep u) := by
  have hs : StronglyMeasurable (rep u) :=
    (Lp.stronglyMeasurable u).indicator Ω.isOpen.measurableSet
  have ht : MemLp (jump r (rep u)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm (jump_measurable r hs).aestronglyMeasurable).mpr
      (h.congr (Eventually.of_forall fun p => (jump_sq _ _ p).symm))
  obtain ⟨hm,hb⟩ := jump_restrict (rep_ae u).symm ht
  refine ⟨hm,(pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq ?_⟩
  rw [← Lp.norm_toLp _ ht,l2_square ht]
  exact integral_congr_ae (Eventually.of_forall (jump_sq _ _))

end CNSAV.Domain
