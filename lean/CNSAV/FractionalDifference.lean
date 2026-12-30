import CNSAV.WeakScalar
import CNSAV.BrokenTransfer

/-! A concrete Slobodeckij class on the plane or the polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} {μ : Measure Plane}
    {f g : Plane → E} {v w : Lp E 2 μ}

/-- Weighted first differences in two dimensions. The diagonal is
assigned zero, and no representative on a null set is preferred. -/
noncomputable def jump (r : ℝ) (f : Plane → E) (p : Plane × Plane) :=
  (Real.sqrt (‖p.1-p.2‖^(2+2*r)))⁻¹ • (f p.1-f p.2)

/-- The jump has precisely the density used in the element argument. -/
theorem jump_sq (r : ℝ) (f : Plane → E) (p : Plane × Plane) :
    ‖jump r f p‖^2=differences r f p := by
  rw [jump,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
    Real.sq_sqrt (by positivity),differences,div_eq_inv_mul]

/-- Strong measurability of the jump for a strongly measurable field. -/
theorem jump_measurable (r : ℝ) (hf : StronglyMeasurable f) :
    StronglyMeasurable (jump r f) := by
  have h : Measurable (fun p : Plane × Plane => (Real.sqrt (‖p.1-p.2‖^(2+2*r)))⁻¹) := by
    fun_prop
  exact h.stronglyMeasurable.smul ((hf.comp_measurable measurable_fst).sub
    (hf.comp_measurable measurable_snd))

variable [SFinite μ]

/-- The two-point mass graph of a scalar, vector or tensor field. -/
theorem jump_graph (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Plane) [SFinite μ] (r : ℝ) :
    Graph (fun (v : Lp E 2 μ) (z : Lp E 2 (μ.prod μ)) => z =ᵐ[μ.prod μ] jump r v) := by
  constructor
  · have h := Lp.coeFn_zero (E := E) (μ := μ) (p := 2)
    filter_upwards [Lp.coeFn_zero (E := E) (μ := μ.prod μ) (p := 2),
      Measure.quasiMeasurePreserving_fst.ae h,Measure.quasiMeasurePreserving_snd.ae h]
      with p hp hx hy
    rw [jump,hp,hx,hy,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,sub_zero,smul_zero]
  · intro x y a b hx hy c
    have h := (Lp.coeFn_add x (c • y)).trans
      (EventuallyEq.add (EventuallyEq.refl _ _) (Lp.coeFn_smul c y))
    filter_upwards [Lp.coeFn_add a (c • b),Lp.coeFn_smul c b,hx,hy,
      Measure.quasiMeasurePreserving_fst.ae h,Measure.quasiMeasurePreserving_snd.ae h]
      with p hp hb ha hc h₁ h₂
    simp only [Pi.add_apply,Pi.smul_apply,jump] at *
    rw [hp,hb,ha,hc,h₁,h₂,add_sub_add_comm,← smul_sub,smul_add,smul_comm c]
  · exact fun _ _ _ h k => Lp.ext (h.trans k.symm)

/-- Concrete fractional membership and the sum of the mass and jump
norms. The measure is used at both points in the double integral. -/
noncomputable def fractionalClass (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Plane) [SFinite μ] (r : ℝ) : ClassNorm (Lp E 2 μ) where
  space := (jump_graph E μ r).domain
  size v := ‖v‖+‖(jump_graph E μ r).map v‖
  nonneg _ := by positivity
  add v _ w _ := by
    rw [map_add]
    linarith only [norm_add_le v w,norm_add_le ((jump_graph E μ r).map v)
      ((jump_graph E μ r).map w)]
  neg _ _ := by simp
  zero := by simp

/-- Square integrability of the two-point difference is equivalent
to membership in the fractional class. -/
theorem fractional_mem : v ∈ (fractionalClass E μ r).space ↔ MemLp (jump r v) 2 (μ.prod μ) := by
  constructor
  · rintro ⟨z,hz⟩
    exact (Lp.memLp z).ae_eq hz
  · intro h
    exact ⟨_,h.coeFn_toLp⟩

/-- The fractional size is an ordinary L² mass plus the L² norm
of a weighted difference. -/
theorem fractional_size (hv : v ∈ (fractionalClass E μ r).space) :
    (fractionalClass E μ r).size v=‖v‖+(eLpNorm (jump r v) 2 (μ.prod μ)).toReal := by
  change ‖v‖+‖(jump_graph E μ r).map v‖=_
  rw [Lp.norm_def ((jump_graph E μ r).map v),eLpNorm_congr_ae ((jump_graph E μ r).spec hv)]

end CNSAV.Domain
