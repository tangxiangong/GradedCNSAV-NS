import CNSAV.CosineLift
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! Construction and identification of the L² representative of the Bessel potential. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}
variable {F H : Fin 2 → SchwartzMap Plane ℂ} {u : Plane → Plane} {i : Fin 2}

/-- Square integrability of a real field with pointwise Schwartz inverse components. -/
theorem pair_mem (he : ∀ j z, (u z j : ℂ)=back (F j) z) : MemLp u 2 volume := by
  apply memLp_piLp_iff.mpr
  intro j
  refine ((back (F j)).memLp 2 volume).re.ae_eq ?_
  filter_upwards with z
  rw [← he]
  rfl

/-- Simultaneously realize the original and lifted field as reciprocal
Schwartz pairs. Both representatives are identified in the volume measure. -/
theorem lift_pair (ha : r/2 ≤ 1) (hv : v ∈ planeSmooth) :
    ∃ (F : Fin 2 → SchwartzMap Plane ℂ) (w : Whole Plane), Represents v F ∧
      Represents w (fun j => times ha (F j)) ∧ w =ᵐ[volume] vectorLift r v := by
  obtain ⟨u,hu,hc,he⟩ := hv
  have hm := pair_mem (vector ha hu hc he)
  refine ⟨_,hm.toLp _,from_test hu hc he,?_,hm.coeFn_toLp⟩
  filter_upwards [hm.coeFn_toLp] with z hz
  intro j
  rw [hz]
  exact vector ha hu hc he j z

/-- The endpoint Lebesgue norm of the measured lift equals the Hilbert norm. -/
theorem lift_mass (he : w =ᵐ[volume] vectorLift r v) :
    (potentials r).potential 1 v=‖w‖ := by
  change (eLpNorm _ (index 1) _).toReal=_
  rw [index_one,← eLpNorm_congr_ae he,Lp.norm_def]

end Potential

end CNSAV.Domain
