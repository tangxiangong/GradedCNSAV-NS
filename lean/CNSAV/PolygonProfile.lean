import CNSAV.RadialProfile
import CNSAV.CriticalEmbedding

/-! The intrinsic difference profile and disk averages inside the original polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
variable {B : Radii Ω} {u v : Velocity Ω} {z w : Plane} {j : Fin 2}

/-- Squared difference on ordered pairs, before insertion of the
fractional weight. The representative used is the mass representative. -/
noncomputable def intrinsic (u : Velocity Ω) : Profile (Plane × Plane) where
  radius p := ‖p.1-p.2‖
  energy p := ‖u p.1-u p.2‖^2
  radial := (measurable_fst.sub measurable_snd).norm
  measurable :=
    (((Lp.stronglyMeasurable u).comp_measurable measurable_fst).sub
      ((Lp.stronglyMeasurable u).comp_measurable measurable_snd)).norm.measurable.pow_const _
  radius_nonneg _ := norm_nonneg _
  nonneg _ := sq_nonneg _
  zero p h := by simp [sub_eq_zero.mp (norm_eq_zero.mp h)]

/-- Squared differences integrated in both points, restricted to
distances at most the trial scale. -/
noncomputable def pairs (u : Velocity Ω) (d : ℝ) :=
  (intrinsic u).ballMass ((area Ω).prod (area Ω)) d

/-- The polygon disk integral is controlled by the intrinsic jump norm. -/
theorem pairs_integral (hr : 0 < r) (hu : u ∈ (fractionalClass Plane (area Ω) r).space) :
    IntegrableOn (fun d => d^(-2*r-3)*pairs u d) (Ioi (0:ℝ)) ∧
    (∫ d in Ioi (0:ℝ), d^(-2*r-3)*pairs u d) ≤
      (2+2*r)⁻¹*‖(jump_graph Plane (area Ω) r).map u‖^2 := by
  rw [jump_integral hu]
  exact (intrinsic u).integrate hr (Critical.integrable hu)

/-- Disk integral centered at a single point. Only points in the
polygon are charged. -/
noncomputable def nearby (u : Velocity Ω) (d : ℝ) (z : Plane) :=
  ∫ w in closedBall z d, ‖u z-u w‖^2 ∂area Ω

/-- The pointwise error budget is nonnegative. -/
theorem nearby_nonneg (u : Velocity Ω) (d : ℝ) (z : Plane) : 0 ≤ nearby u d z :=
  integral_nonneg fun _ => sq_nonneg _

/-- A fixed center gives an integrable majorant on the entire polygon. -/
theorem fixed_center (u : Velocity Ω) (z : Plane) :
    Integrable (fun w => ‖u z-u w‖^2) (area Ω) :=
  mass_integrable ((memLp_const (u z)).sub (Lp.memLp u))

/-- Fubini for the scale-restricted error. -/
theorem nearby_integral (u : Velocity Ω) (d : ℝ) :
    Integrable (nearby u d) (area Ω) ∧ (∫ z, nearby u d z ∂area Ω) = pairs u d := by
  let A := {p | (intrinsic u).radius p ≤ d}
  have ha : MeasurableSet A := measurableSet_le (intrinsic u).radial measurable_const
  let g := A.indicator (intrinsic u).energy
  have hi : Integrable g ((area Ω).prod (area Ω)) := by
    have hf := (Lp.memLp u).comp_fst (area Ω)
    have hs := (Lp.memLp u).comp_snd (area Ω)
    exact (mass_integrable (hf.sub hs)).indicator ha
  have he (z) : (∫ w, g (z,w) ∂area Ω) = nearby u d z := by
    rw [nearby,← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards with w
    simp [g,A,indicator,intrinsic,mem_closedBall,dist_comm w z,dist_eq_norm]
  simp_rw [← show (fun z => ∫ w, g (z,w) ∂area Ω)=nearby u d from funext he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod _ hi]
  exact integral_indicator ha

end Upper

end CNSAV.Domain
