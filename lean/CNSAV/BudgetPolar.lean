import CNSAV.Couples
import CNSAV.RadialWeight

/-! Converting the one-dimensional quadratic interpolation budget to a planar radial majorant. -/

namespace CNSAV.Scale
open Set MeasureTheory Filter Metric
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Couple V} {x : V} {m a b C d r : ℝ}

/-- Polar integration factor in two dimensions for the chosen volume. -/
noncomputable def circleFactor := (2:ℝ)*volume.real (ball (0:FEM.Plane) 1)

/-- The polar factor is nonnegative. -/
theorem circleFactor_nonneg : 0 ≤ circleFactor :=
  mul_nonneg zero_le_two measureReal_nonneg

/-- The kernel inherited from the intrinsic fractional difference. -/
noncomputable def Couple.planar (L : Couple V) (x : V) (r : ℝ) (z : FEM.Plane) :=
  L.key x ‖z‖ / ‖z‖^(2+2*r)

/-- Planar integration uses exactly the original K weight, with no
subcritical loss at the origin. -/
theorem Couple.Budget.polar (hb : L.Budget x r C) :
    Integrable (L.planar x r) ∧ (∫ z, L.planar x r z) ≤ circleFactor*C^2 := by
  let f (d : ℝ) := L.key x d/d^(2+2*r)
  have he : (fun d : ℝ => d^(Module.finrank ℝ FEM.Plane-1) • f d)
      =ᵐ[volume.restrict (Ioi (0:ℝ))] L.integrand x r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with d hd
    have hp : 0 < d := hd
    change d^(Module.finrank ℝ FEM.Plane-1) • f d=L.integrand x r d
    simp only [FEM.Plane,finrank_euclideanSpace_fin,show (2:ℕ)-1=1 by decide,
      pow_one,smul_eq_mul,f,integrand,weight]
    rw [show -2*r-1=1+ -(2+2*r) by ring,Real.rpow_add hp 1,Real.rpow_one,
      Real.rpow_neg hp.le,div_eq_mul_inv]
    ring
  refine ⟨(integrable_fun_norm_addHaar (volume : Measure FEM.Plane) (f := f)).mpr
    (hb.1.congr_fun_ae he.symm),?_⟩
  change (∫ z : FEM.Plane, f ‖z‖) ≤ _
  rw [integral_fun_norm_addHaar,integral_congr_ae he]
  simpa [FEM.Plane,circleFactor,smul_eq_mul,mul_assoc] using
    mul_le_mul_of_nonneg_left hb.2 circleFactor_nonneg

end CNSAV.Scale
