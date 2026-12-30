import CNSAV.RTSecondOrder
import CNSAV.CanonicalRT
import CNSAV.BrokenEnergy

/-! The local broken Hessian is controlled by the actual two gradient columns on that element. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e : Fin 3 → ℝ × ℝ} {L : Plane →L[ℝ] Plane}
variable {F : Whole Plane} {G : Whole (Plane →L[ℝ] Plane)} {B : Radii simplex}
    {P Q : Plane → Plane →L[ℝ] Plane}
variable {p : Plane → Tensor} {H : Plane → Plane →L[ℝ] Tensor}
    {u : Velocity Ω} {l : Fin n}

/-- A single weak Hessian column contributes at most its Frobenius norm. -/
theorem column_bound (i : Fin 2) (w : Tensor) : ‖liftColumn i w‖ ≤ ‖w‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖injectColumn i (multiply v w)‖ ≤ _
  rw [injectColumn_norm,mul_comm]
  exact multiply_bound _ _

/-- Pointwise squared bound for the sum of the two columns in the operator norm. -/
theorem column_pair (w z : Tensor) :
    ‖liftColumn 0 w+liftColumn 1 z‖^2 ≤ 2*(‖w‖^2+‖z‖^2) := by
  have h := (norm_add_le (liftColumn 0 w) (liftColumn 1 z)).trans
    (add_le_add (column_bound _ _) (column_bound _ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖w‖-‖z‖)]

private theorem weighted_sum {μ : Measure Plane} {p q r : Plane → ℝ}
    (hp : Integrable p μ) (hq : Integrable q μ) (hr : Integrable r μ)
    (he : ∀ᵐ x ∂μ, p x ≤ 2*(q x+r x)) :
    (∫ x, p x ∂μ) ≤ 2*((∫ x, q x ∂μ)+∫ x, r x ∂μ) := by
  rw [← integral_add hq hr,← integral_const_mul]
  exact integral_mono_ae hp ((hq.add hr).const_mul 2) he

private theorem pair_mass (mesh : Triangulation Ω n h A) (l : Fin n)
    {E : Type} [NormedAddCommGroup E] (U : Mass Ω E) (W Z : MatrixField Ω)
    (e : ∀ᵐ x ∂volume, ‖rep U x‖^2 ≤ 2*(‖rep W x‖^2+‖rep Z x‖^2)) :
    cellSquare mesh U l ≤ 2*(cellSquare mesh W l+cellSquare mesh Z l) := by
  have hi {F : Type} [NormedAddCommGroup F] (v : Mass Ω F) :
      Integrable (fun x => ‖rep v x‖^2) (volume.restrict (interior (mesh.elem l).cell)) :=
    mass_integrable ((rep_mem v).restrict _)
  exact weighted_sum (hi U) (hi W) (hi Z) (ae_restrict_of_ae e)

private theorem columns_ae (W Z : MatrixField Ω) :
    ∀ᵐ x ∂volume, ‖rep ((liftColumn 0).compLp W+(liftColumn 1).compLp Z) x‖^2 ≤
      2*(‖rep W x‖^2+‖rep Z x‖^2) := by
  filter_upwards [rep_add ((liftColumn 0).compLp W) ((liftColumn 1).compLp Z),
    rep_comp (liftColumn 0) W,rep_comp (liftColumn 1) Z] with x hx h₀ h₁
  rw [hx,Pi.add_apply,h₀,h₁]
  exact column_pair _ _

/-- Control the mass of the interior derivative of the matrix gradient
without changing the local cells or replacing them by a global norm. -/
theorem hessian_mass (mesh : Triangulation Ω n h A) (hu : u ∈ strong Ω) (l : Fin n) :
    cellSquare mesh (differential mesh (grad Ω u)) l ≤
      2*(cellSquare mesh (grad Ω (derivative Ω 0 u)) l+
        cellSquare mesh (grad Ω (derivative Ω 1 u)) l) := by
  rw [(strong_cells mesh hu).value]
  exact pair_mass mesh l _ _ _ (columns_ae _ _)

end Raviart

end CNSAV.Domain
