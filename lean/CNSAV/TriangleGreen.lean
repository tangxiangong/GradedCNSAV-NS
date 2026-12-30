import CNSAV.AffineDivergence

/-! The affine Green formula used to verify exact divergence freedom of the canonical Raviart–Thomas interpolant. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Whole E} {p : Plane → E} {s r : ℕ → ℝ} {c x : Plane}
variable {T : Triangle} {f : Plane → Plane} {δ k : Plane → ℝ}
    {K O : Set Plane} {R a b : ℝ} {u v z : Plane} {F : Whole Plane} {D : Whole ℝ}

private theorem bounded_weight (T : Triangle) (w : Plane → ℝ) (hw : Continuous w) :
    MemLp w ⊤ (volume.restrict (interior T.cell)) := by
  obtain ⟨C,hC⟩ := T.compact.exists_bound_of_continuousOn hw.continuousOn
  exact memLp_top_of_bound hw.aestronglyMeasurable C
    ((ae_restrict_mem isOpen_interior.measurableSet).mono fun x hx => hC x (interior_subset hx))

private theorem weighted_mass (T : Triangle) {w : Plane → ℝ} (hw : Continuous w)
    (hm : MemLp f 2 (volume.restrict (interior T.cell))) :
    MemLp (fun x => w x • f x) 2 (volume.restrict (interior T.cell)) :=
  by
    obtain ⟨C,hC⟩ := T.compact.exists_bound_of_continuousOn hw.continuousOn
    apply hm.of_le_mul (c := C) (hw.aestronglyMeasurable.smul hm.1)
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x (interior_subset hx)) (norm_nonneg _)

private theorem weighted_source (T : Triangle) {w : Plane → ℝ} (hw : Continuous w)
    (hm : MemLp f 2 (volume.restrict (interior T.cell)))
    (hd : MemLp δ 2 (volume.restrict (interior T.cell))) (u : Plane) :
    MemLp (fun x => w x*δ x+⟪f x,u⟫) 2 (volume.restrict (interior T.cell)) := by
  have hwd : MemLp (fun x => w x*δ x) 2 (volume.restrict (interior T.cell)) :=
    hd.mul' (bounded_weight T w hw)
  exact hwd.add (hm.inner_const (𝕜 := ℝ) u)

private theorem weighted_flux {w : Plane → ℝ} (hw : Continuous w)
    (hf : ContinuousOn f T.cell) (hm : MemLp f 2 (volume.restrict (interior T.cell)))
    (hd : MemLp δ 2 (volume.restrict (interior T.cell)))
    (h : DivIn (interior T.cell) (fun x => w x • f x) (fun x => w x*δ x+⟪f x,u⟫)) :
    (∫ x in interior T.cell, w x*δ x)+cellMoment T f u=
      ∑ j, edgeFlux T (fun x => w x • f x) j := by
  have hi : IntegrableOn (fun x => w x*δ x) (interior T.cell) volume :=
    (compact_mass T.compact hw).integrable_mul hd
  have hj : IntegrableOn (fun x => ⟪f x,u⟫) (interior T.cell) volume :=
    ((hf.inner continuousOn_const).integrableOn_compact T.compact).mono_set interior_subset
  rw [cellMoment,← integral_add hi hj]
  exact continuous_flux (f := fun x => w x • f x) (δ := fun x => w x*δ x+⟪f x,u⟫)
    (hw.continuousOn.smul hf) (weighted_mass T hw hm) (weighted_source T hw hm hd u) h

private theorem weighted_face (T : Triangle) (u : Plane) (a : ℝ) (f : Plane → Plane)
    (j : Fin 3) :
    edgeFlux T (fun x => (⟪u,x⟫+a) • f x) j=faceMoment T f j u a := by
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [real_inner_smul_left,mul_comm]

/-- Integration by parts with each affine pressure, for both possible
orientations and all continuous representatives of a weak H(div) field. -/
theorem triangle_green : TriangleGreen := by
  intro T f δ hf hm hd h u a
  have hw : Continuous (fun x => ⟪u,x⟫+a) :=
    (continuous_const.inner continuous_id).add continuous_const
  have he := weighted_flux hw hf hm hd (h.affine hf hd u a)
  simp_rw [weighted_face] at he
  rw [eq_sub_iff_add_eq,← he]
  exact congrArg (· + cellMoment T f u)
    (integral_congr_ae (Eventually.of_forall fun x => mul_comm (δ x) (⟪u,x⟫+a)))

end CNSAV.Domain
