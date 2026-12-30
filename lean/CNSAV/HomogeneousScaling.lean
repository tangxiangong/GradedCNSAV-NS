import CNSAV.PairDilation
import CNSAV.ScaledGradient

/-! Exact scaling at order 1+r in the intrinsic two-dimensional norm. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- The homogeneous order 1+r term is the jump norm of the weak
gradient. The total linear representative is used on its domain. -/
noncomputable def homogeneous (r : ℝ) (x : Whole Plane) :=
  ‖(jump_graph Tensor volume r).map (wholeGradient x)‖

/-- Scaling an L² tensor as a gradient transports its weighted
difference, with the correct cancellation of the two Jacobians. -/
theorem scale_gradient_jump (c : Plane) (hp : 0 < s)
    (hg : G ∈ (fractionalClass Tensor volume r).space) :
    s • scaleAt c s Tensor G ∈ (fractionalClass Tensor volume r).space ∧
    ‖(jump_graph Tensor volume r).map (s • scaleAt c s Tensor G)‖=
      s^r*‖(jump_graph Tensor volume r).map G‖ := by
  let v := (jump_graph Tensor volume r).map G
  have hv : v =ᵐ[volume.prod volume] jump r G := (jump_graph Tensor volume r).spec hg
  have hq : Measure.QuasiMeasurePreserving (Prod.map (zoom c s) (zoom c s)) volume volume :=
    ⟨(zoom_meas _ _).prodMap (zoom_meas _ _),by
      rw [zoom_pair_map c hp]
      exact Measure.smul_absolutelyContinuous.trans Measure.smul_absolutelyContinuous⟩
  have hf : v =ᵐ[volume] jump r G := by rwa [Measure.volume_eq_prod]
  have hm : MemLp v 2 volume := by rw [Measure.volume_eq_prod]; exact Lp.memLp v
  obtain ⟨h,he⟩ := two_point_norm c hp (Lp.stronglyMeasurable v) hm
  have ha : hm.toLp v=v := by
    apply Lp.ext
    exact hm.coeFn_toLp
  rw [ha] at he
  have hj : (s^2*s^r) • h.toLp _ =ᵐ[volume]
      jump r (s • scaleAt c s Tensor G : Whole Tensor) := by
    have hz := jump_congr ((Lp.coeFn_smul s (scaleAt c s Tensor G)).trans
      ((scaleAt_ae c hp G).const_smul s)) r
    rw [jump_scale c hp,← Measure.volume_eq_prod] at hz
    exact (Lp.coeFn_smul _ _).trans (((h.coeFn_toLp.trans (hq.ae_eq hf)).const_smul _).trans hz.symm)
  refine ⟨⟨_,hj⟩,?_⟩
  rw [(jump_graph Tensor volume r).eval hj,norm_smul,Real.norm_of_nonneg (by positivity),he]
  change _=s^r*‖v‖
  field_simp

/-- The homogeneous term scales by the factor s^r and the scaled
velocity remains in H^(1+r). -/
theorem scaleAt_high (c : Plane) (hp : 0 < s) (hx : x ∈ (wholeHigh r).space) :
    scaleAt c s Plane x ∈ (wholeHigh r).space ∧
      homogeneous r (scaleAt c s Plane x)=s^r*homogeneous r x := by
  obtain ⟨hm,he⟩ := scaleAt_first c hp (x := x) hx.1
  refine ⟨⟨hm,?_⟩,?_⟩
  · change wholeGradient _ ∈ (fractionalClass Tensor volume r).space
    rw [he]
    exact (scale_gradient_jump c hp hx.2).1
  · rw [homogeneous,he]
    exact (scale_gradient_jump c hp hx.2).2

end CNSAV.Domain
