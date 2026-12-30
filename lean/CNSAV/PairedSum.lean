import CNSAV.TileIntegral
import CNSAV.PairedLower

/-! Lifting the two local inequalities to the entire trial mesh without a dependence on the number of cells. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}
open Domain.Mixed FEM.Fan
variable {g : Tile m → Plane} {Y : Plane → ℝ} {q : Scalar box} {w : Velocity box}

variable {P Q : Tile m → Plane → ℝ}

private theorem integrable_pull (hf : Continuous φ) :
    IntegrableOn φ (interior reference) :=
  (hf.continuousOn.integrableOn_compact compact_reference).mono_set interior_subset

/-- Both orientations can be summed before comparing element integrals.
The factor two from the involution cancels on the two sides. -/
theorem total_le (hp : ∀ u, Continuous (P u)) (hq : ∀ u, Continuous (Q u))
    (h : ∀ u, ∀ y ∈ reference, P u y+P u.partner y ≤ Q u y+Q u.partner y) :
    total P ≤ total Q := by
  have ha : total P+total (fun u => P u.partner) ≤
      total Q+total (fun u => Q u.partner) := by
    unfold total
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    rw [← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ u.triangle.jac_pos.le
    have hi := fun i => integrable_pull (hp i)
    have hj := fun i => integrable_pull (hq i)
    rw [← integral_add (hi u) (hi u.partner),← integral_add (hj u) (hj u.partner)]
    apply integral_mono_ae ((hi _).add (hi _)) ((hj _).add (hj _))
    exact (ae_restrict_mem isOpen_interior.measurableSet).mono fun y hy => h u y (interior_subset hy)
  rw [total_partner,total_partner] at ha
  linarith only [ha]

/-- Continuous representative of the paired velocity in the reference chart. -/
theorem paired_cont (Y : Plane → ℝ) (g : Tile m → Plane) (u : Tile m) :
    Continuous (fun y => paired Y g u (u.triangle.map y)) :=
  (paired_poly Y g u).smooth.continuous.comp u.triangle.change.continuous

/-- Actual gradient mass is the total of the constant element densities. -/
theorem Representation.gradient_total (h : Representation q w Y g) (hm : 0 < m) :
    ‖gradQ box q‖^2=total (fun u _ => ‖g u‖^2) := by
  rw [mass_square]
  exact total_eq (P := fun u _ => ‖g u‖^2) hm (mass_integrable (Lp.memLp (gradQ box q)))
    fun u => (h.gradient u).mono fun _ he => congrArg (fun x => ‖x‖^2) he

/-- Actual velocity mass in the same reference chart. -/
theorem Representation.mass_total (h : Representation q w Y g) (hm : 0 < m) :
    ‖w‖^2=total (fun u y => ‖paired Y g u (u.triangle.map y)‖^2) := by
  rw [mass_square]
  exact total_eq (P := fun u x => ‖paired Y g u x‖^2) hm (mass_integrable (Lp.memLp w))
    fun u => (h.field u).mono fun _ he => congrArg (fun x => ‖x‖^2) he

/-- Actual work of the pressure gradient on the paired velocity. -/
theorem Representation.work_total (h : Representation q w Y g) (hm : 0 < m) :
    ⟪gradQ box q,w⟫=total (fun u y => ⟪g u,paired Y g u (u.triangle.map y)⟫) := by
  rw [L2.inner_def]
  refine total_eq (P := fun u x => ⟪g u,paired Y g u x⟫) hm
    (L2.integrable_inner (𝕜 := ℝ) _ _) ?_
  intro u
  filter_upwards [h.gradient u,h.field u] with x hg hw
  rw [hg,hw]

end Tile

end CNSAV.Experiment
