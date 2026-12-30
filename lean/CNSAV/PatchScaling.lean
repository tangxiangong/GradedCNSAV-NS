import CNSAV.CellPair
import CNSAV.PatchDecay
import CNSAV.PatchVariation

/-! Two-point scaling of the actual packet under a nonorthogonal affine map. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}

/-- Jump density of the fixed pullback profile with physical distance
measured by the slanted matrix on parameter differences. -/
noncomputable def profileJump (r : ℝ) (p : Plane × Plane) :=
  ‖profile p.1-profile p.2‖^2/‖F (p.1-p.2)‖^(2+2*r)

/-- The constant before the normalized amplitude and support powers. -/
noncomputable def profileCost (r : ℝ) :=
  ((752:ℝ)/25)^2*∫ p in referencePairs, profileJump r p

/-- Pointwise scaling of the jump including both Jacobians. The
formula includes the diagonal with the convention from `differences`. -/
theorem scaled_density (r a : ℝ) (x : Plane) (hs : 0 < s) (p : Plane × Plane) :
    let T := slant x hs.ne'
    T.jac^2*differences r (fun z => a • curlBubble T z) (T.pairMap p)=
      ((752:ℝ)/25)^2*(a^2/s^(2*r))*profileJump r p := by
  let T := slant x hs.ne'
  have he : T.map p.1-T.map p.2=s • F (p.1-p.2) := by
    rw [Triangle.map,Triangle.map,add_sub_add_right_eq_sub,← map_sub]
    exact slant_frame _ _ _
  change T.jac^2*(‖a • curlBubble T (T.map p.1)-a • curlBubble T (T.map p.2)‖^2/
    ‖T.map p.1-T.map p.2‖^(2+2*r))=_
  rw [he,← smul_sub]
  unfold T
  rw [slant_curl,slant_curl,← smul_sub,slant_jac,norm_smul,norm_smul,norm_smul,
    Real.norm_of_nonneg hs.le,Real.norm_of_nonneg (inv_pos.mpr hs).le,
    Real.mul_rpow hs.le (norm_nonneg _),Real.rpow_add hs,Real.rpow_two,
    mul_pow,Real.norm_eq_abs,profileJump]
  simp only [div_eq_mul_inv,mul_inv,inv_pow,mul_pow,sq_abs]
  field_simp

/-- Exact squared local seminorm with the paper's normalization,
for any open patch and arbitrary fractional parameter. -/
theorem patch_scaling (r : ℝ) (n : ℕ) :
    (∫ p in patchSet n ×ˢ patchSet n,
        differences r (fun z => amplitude n • curlBubble (patch n) z) p)=
      profileCost r*amplitude n^2/pitch (n+1)^(2*r) := by
  rw [patchSet,Triangle.pair_cell,← integral_const_mul]
  unfold patch
  simp_rw [scaled_density r (amplitude n) _ (pitch_pos (n+1)),integral_const_mul]
  unfold profileCost
  ring

end CNSAV.Experiment
