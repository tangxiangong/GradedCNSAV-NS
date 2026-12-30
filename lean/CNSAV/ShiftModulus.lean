import CNSAV.CriticalEmbedding
import CNSAV.KernelDifference

/-! Fractional energy in displacement coordinates and the integrated translation modulus. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}

/-- Translation difference, with sign chosen for convolution. -/
noncomputable def delta (x : Whole Plane) (p z : Plane) := x z - x (z-p)

/-- Measurability before slicing in the displacement. -/
theorem delta_measurable (x : Whole Plane) : StronglyMeasurable (Function.uncurry (delta x)) :=
  ((Lp.stronglyMeasurable x).comp_measurable measurable_snd).sub
    ((Lp.stronglyMeasurable x).comp_measurable (measurable_snd.sub measurable_fst))

/-- For each shift the translation difference belongs to the mass space. -/
theorem delta_mem (x : Whole Plane) (p : Plane) : MemLp (delta x p) 2 volume :=
  (Lp.memLp x).sub ((Lp.memLp x).comp_measurePreserving (measurePreserving_sub_right volume p))

/-- Squared L² translation modulus at a vector displacement. -/
noncomputable def modulus (x : Whole Plane) (p : Plane) := ∫ z, ‖delta x p z‖^2

/-- Measurability of the translation modulus on the displacement plane. -/
theorem modulus_measurable (x : Whole Plane) : StronglyMeasurable (modulus x) :=
  ((delta_measurable x).norm.pow 2).integral_prod_right'

/-- Translation differences agree with the mass-space shift operators. -/
theorem delta_eq (x : Whole Plane) (p : Plane) :
    (delta_mem x p).toLp _=x-shift Plane (-p) x := by
  apply Lp.ext
  refine (delta_mem x p).coeFn_toLp.trans (EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm)
  filter_upwards [shift_ae (-p) x] with z hz
  simp only [delta,Pi.sub_apply,hz,sub_eq_add_neg]

/-- Translation preserves mass, giving a uniform majorant at every displacement. -/
theorem delta_bound (x : Whole Plane) (p : Plane) :
    ‖(delta_mem x p).toLp _‖ ≤ 2*‖x‖ := by
  rw [delta_eq,two_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [LinearIsometry.norm_map])

/-- The ordered-pair change of variables preserves volume. -/
theorem displacement :
    MeasurePreserving (fun p : Plane × Plane => (p.2,p.2-p.1))
      (volume.prod volume) (volume.prod volume) := by
  have h := ((MeasurePreserving.id (volume : Measure Plane)).prod
      (Measure.measurePreserving_neg (volume : Measure Plane))).comp
    (measurePreserving_prod_sub_swap _ _)
  simpa only [Function.comp_def,Prod.map_apply,id_eq,neg_sub] using h

/-- The weighted integral of the modulus equals precisely the squared
intrinsic seminorm. This includes the diagonal where the modulus vanishes. -/
theorem weighted (hv : x ∈ (fractionalClass Plane volume r).space) :
    Integrable (fun p => modulus x p/‖p‖^(2+2*r)) ∧
    (∫ p, modulus x p/‖p‖^(2+2*r)) = ‖(jump_graph Plane volume r).map x‖^2 := by
  let F := differences r x
  let T := fun p : Plane × Plane => (p.2,p.2-p.1)
  have hi : Integrable F (volume.prod volume) := Critical.integrable hv
  have hm : Integrable (F ∘ T) (volume.prod volume) :=
    displacement.integrable_comp_of_integrable hi
  have he (p) : (∫ z, (F ∘ T) (p,z)) = modulus x p/‖p‖^(2+2*r) := by
    simp only [F,T,Function.comp_apply,differences,sub_sub_cancel,modulus,delta,integral_div]
  refine ⟨by simp_rw [← he]; exact hm.integral_prod_left,?_⟩
  have hf : StronglyMeasurable F :=
    (differences_measurable (Lp.stronglyMeasurable x).measurable r).stronglyMeasurable
  have hg := integral_map (μ := volume.prod volume) displacement.measurable.aemeasurable
    hf.aestronglyMeasurable
  rw [displacement.map_eq] at hg
  simp_rw [← he]
  rw [← integral_prod _ hm,jump_integral hv]
  exact hg.symm

end Upper

end CNSAV.Domain
