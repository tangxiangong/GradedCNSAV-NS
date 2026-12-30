import CNSAV.DiskMean
import CNSAV.DirichletShift

/-! An integral bound for the common disk discrepancy from the H¹ translation estimate of the zero extension. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed

/-- The same translation estimate as on the plane holds on the original
polygon for the zero extension of a no-slip field. -/
theorem shifted (hu : u ∈ dir Ω) (z : Plane) :
    Integrable (fun x => ‖rep u x-rep u (x+z)‖^2) (area Ω) ∧
    (∫ x, ‖rep u x-rep u (x+z)‖^2 ∂area Ω) ≤ ‖z‖^2*‖grad Ω u‖^2 := by
  let X := spread Ω Plane u
  let Z := localize Ω Plane (X-shift Plane z X)
  have he : Z =ᵐ[area Ω] (fun x => rep u x-rep u (x+z)) :=
    (localize_ae Ω _).trans (ae_restrict_of_ae ((Lp.coeFn_sub _ _).trans
      ((spread_ae u).sub (shift_rep z (spread_ae u)))))
  have hg : wholeGradient X=spread Ω Tensor (grad Ω u) := whole_graph.eval (spread_gradient hu)
  have hb := (localize_le Ω _).trans (shift_bound first_core (spread_first hu).1 z)
  rw [hg,LinearIsometry.norm_map] at hb
  have h' := he.mono fun _ eq => congrArg (fun v => ‖v‖^2) eq
  refine ⟨(mass_integrable (Lp.memLp Z)).congr h',?_⟩
  rw [← integral_congr_ae h',← mul_pow]
  exact (mass_square Z).ge.trans (pow_le_pow_left₀ (norm_nonneg _) hb _)

/-- Translate the local disk to the origin before interchanging the
base point and the displacement. -/
theorem centered (u : Velocity Ω) (r : ℝ) (x : Plane) :
    variation u r x (rep u x)=∫ z in ball (0:Plane) r, ‖rep u x-rep u (x+z)‖^2 := by
  rw [variation,← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self _ x,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with z
  have he : x+z ∈ ball x r ↔ z ∈ ball (0:Plane) r := by simp [mem_ball,dist_eq_norm]
  by_cases hz : z ∈ ball (0:Plane) r
  · rw [indicator_of_mem hz,indicator_of_mem (he.mpr hz)]
  · rw [indicator_of_notMem hz,indicator_of_notMem (mt he.mp hz)]

/-- Integrating the common variation costs only disk area times the
maximal squared shift, independently of the number of cells. -/
theorem integrated (hu : u ∈ dir Ω) (r : ℝ) :
    Integrable (fun x => variation u r x (rep u x)) (area Ω) ∧
    (∫ x, variation u r x (rep u x) ∂area Ω) ≤ volume.real (ball (0:Plane) r)*
      (r^2*‖grad Ω u‖^2) := by
  let D := ball (0:Plane) r
  let P (z x : Plane) := ‖rep u x-rep u (x+z)‖^2
  have hb : ∀ᵐ z ∂volume.restrict D, (∫ x, P z x ∂area Ω) ≤ r^2*‖grad Ω u‖^2 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [mem_ball,dist_zero_right] at hz
    exact (shifted hu z).2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (sq_nonneg _))
  have hi : IntegrableOn (fun _ : Plane => r^2*‖grad Ω u‖^2) D :=
    integrableOn_const measure_ball_lt_top.ne
  have hm : StronglyMeasurable (Function.uncurry P) := by
    have ht : StronglyMeasurable (rep u) := (Lp.stronglyMeasurable u).indicator Ω.isOpen.measurableSet
    exact ((ht.comp_measurable measurable_snd).sub
      (ht.comp_measurable (measurable_snd.add measurable_fst))).norm.pow _
  have h : Integrable (Function.uncurry P) ((volume.restrict D).prod (area Ω)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun z => (shifted hu z).1,
      hi.mono' hm.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [hb] with z hz
    simp only [Function.uncurry,P,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact hz
  have he := integral_mono_ae h.integral_prod_left hi hb
  rw [setIntegral_const,smul_eq_mul] at he
  simp_rw [centered]
  exact ⟨h.integral_prod_right,(integral_integral_swap h).ge.trans he⟩

end Mixed

end CNSAV.Domain
