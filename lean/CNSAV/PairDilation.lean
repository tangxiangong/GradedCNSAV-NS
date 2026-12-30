import CNSAV.ScaledMass

/-! Scaling of the weighted two-point difference with both area factors. -/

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

omit [NormedSpace ℝ E] in
/-- Simultaneous change of variables in the mass norm of a two-point
function. The product measure contributes a factor s⁻² in L². -/
theorem two_point_norm {f : Plane × Plane → E} (c : Plane) (hp : 0 < s)
    (hf : StronglyMeasurable f) (hi : MemLp f 2 volume) :
    ∃ h : MemLp (f ∘ Prod.map (zoom c s) (zoom c s)) 2 volume,
      ‖h.toLp _‖=s⁻¹^2*‖hi.toLp _‖ := by
  have hm := ((zoom_meas c s).prodMap (zoom_meas c s)).aemeasurable
    (μ := (volume : Measure (Plane × Plane)))
  have h : MemLp (f ∘ Prod.map (zoom c s) (zoom c s)) 2 volume := by
    apply MemLp.comp_of_map _ hm
    rw [zoom_pair_map c hp]
    exact (hi.smul_measure ENNReal.ofReal_ne_top).smul_measure ENNReal.ofReal_ne_top
  refine ⟨h,(sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  have he := integral_map (f := fun z => ‖f z‖^2) hm
    (hf.norm.pow _).aestronglyMeasurable
  rw [zoom_pair_map c hp,integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,smul_eq_mul] at he
  rw [l2_square,mul_pow,l2_square]
  exact he.symm.trans (by ring)

/-- Pointwise transformation of a gradient jump, including the factor
s from the weak derivative and the kernel of order 1+r. -/
theorem jump_scale (c : Plane) (hp : 0 < s) (r : ℝ) (f : Plane → E) :
    jump r (s • (f ∘ zoom c s))=
      (s^2*s^r) • (jump r f ∘ Prod.map (zoom c s) (zoom c s)) := by
  funext p
  have h : zoom c s p.1-zoom c s p.2=s • (p.1-p.2) := by unfold zoom; module
  have hs : Real.sqrt (s^(2+2*r))=s*s^r := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,show (2+2*r)*(1/2)=1+r by ring,
      Real.rpow_add hp,Real.rpow_one]
  simp only [jump,Pi.smul_apply,Function.comp_apply,Prod.map_fst,Prod.map_snd,h,
    norm_smul,Real.norm_of_nonneg hp.le,Real.mul_rpow hp.le (norm_nonneg _),
    Real.sqrt_mul (show 0 ≤ s^(2+2*r) by positivity),hs,← smul_sub,smul_smul]
  congr 1
  have hsr := Real.rpow_pos_of_pos hp r
  rw [mul_inv_rev,mul_inv_rev]
  field_simp

end CNSAV.Domain
