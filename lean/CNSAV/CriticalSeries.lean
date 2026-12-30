import CNSAV.DyadicPatches
import Mathlib.Analysis.PSeries

/-! The physical packets and the convergent orthogonal series with harmonic coefficients. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}

/-- The velocity from the zero extension of the signed polynomial
on the triangle with paper index `n+1`. -/
noncomputable def packet (n : ℕ) : Velocity box :=
  (bubble_stream (T := patch n) (patch_inside n)).choose

/-- Distributional certificate, including the zero boundary condition. -/
theorem packet_stream (n : ℕ) :
    StreamDatum (patchSet n) ((patch n).transport alternating) (curlBubble (patch n))
      (packet n) := (bubble_stream (T := patch n) (patch_inside n)).choose_spec

/-- Exact mass, so one common normalization applies at every depth. -/
theorem packet_square (n : ℕ) : ‖packet n‖^2=83/3908520 :=
  bubble_norm _ _ (packet_stream n)

/-- The common norm used in the paper is nonzero. -/
theorem packet_pos (n : ℕ) : 0 < ‖packet n‖ := by
  have h := packet_square n
  nlinarith [norm_nonneg (packet n)]

/-- Distinct packets are orthogonal because their extended
representatives have disjoint support up to null sets. -/
theorem packet_orthogonal (hne : i ≠ j) : ⟪packet i,packet j⟫=0 := by
  rw [(packet_stream i).pair isOpen_interior.measurableSet]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (patchSet i) from
    isOpen_interior.measurableSet),ae_restrict_of_ae (packet_stream j).velocity] with x hx he
  rw [he,indicator_of_notMem (disjoint_left.mp (patch_disjoint hne) hx),inner_zero_right]
  rfl

/-- Normalized velocity, divided by the norm at depth one. -/
noncomputable def unitPacket (n : ℕ) := ‖packet 0‖⁻¹ • packet n

/-- Orthogonality and a common norm give an orthonormal system
without any regularity assertion at positive derivative order. -/
theorem unit_orthonormal : Orthonormal ℝ unitPacket := by
  constructor
  · intro n
    have he := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((packet_square n).trans (packet_square 0).symm)
    rw [unitPacket,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (packet_pos _)),he,
      inv_mul_cancel₀ (packet_pos _).ne']
  · intro i j hij
    rw [unitPacket,unitPacket,real_inner_smul_left,real_inner_smul_right,
      packet_orthogonal hij,mul_zero,mul_zero]

/-- Denominator of the `n+1` term as prescribed in the manuscript. -/
noncomputable def amplitude (n : ℕ) := (((n:ℝ)+1)*‖packet 0‖)⁻¹

/-- The `n+1` term of the series, without the background hat. -/
noncomputable def term (n : ℕ) : Velocity box := amplitude n • packet n

/-- The harmonic series of velocities converges in the L² space by
square summability of its coefficients. -/
theorem term_summable : Summable term := by
  let a := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have h : Summable (fun n => ‖a n‖^2) := by
    have h₁ := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 2))
    simpa [a,Real.norm_eq_abs,sq_abs,one_div] using h₁
  have he := (unit_orthonormal.orthogonalFamily.summable_iff_norm_sq_summable a).mpr h
  refine he.congr (fun n => ?_)
  change a n • unitPacket n=term n
  rw [unitPacket,smul_smul,term,amplitude,mul_inv]

/-- Fixed velocity obtained by adding the full series to the background. -/
noncomputable def critical (u : Velocity box) := u+∑' n, term n

/-- For a free background the sum is free including its normal condition. -/
theorem critical_free (h : u ∈ free box) : critical u ∈ free box := by
  apply (free box).add_mem h
  apply (gradients box).isClosed_orthogonal.mem_of_tendsto term_summable.hasSum
  filter_upwards with I
  exact (free box).sum_mem fun n _ => (free box).smul_mem _ (packet_stream n).free

end CNSAV.Experiment
