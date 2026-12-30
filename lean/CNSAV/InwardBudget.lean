import CNSAV.ModulusBudget
import CNSAV.InwardCost
import CNSAV.InwardGradient

/-! Positive-radius comparison and unrestricted polygon interpolation for every order from zero to one. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
variable {B : Radii Ω} {u v : Velocity Ω} {z w : Plane} {j : Fin 2}
open Scale

/-- The scalar disk cost bounds the polygon trial. At large radii the zero
trial suffices. The coefficient depends only on the radii and fixed kernel. -/
theorem polygon_trial (B : Radii Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, ∀ u : Velocity Ω, ∀ d : ℝ, 0 < d →
      (lowCouple (sobolev Ω r)).key u d ≤ 8*d^2*‖u‖^2+C*(d⁻¹^2*pairs u d) := by
  obtain ⟨A,ha,hm⟩ := trial_bound B
  obtain ⟨F,hf,hu⟩ := trial_slope B (axis 0)
  obtain ⟨D,hd,hv⟩ := trial_slope B (axis 1)
  refine ⟨A+4*(F+D),by positivity,?_⟩
  intro r u d hp
  let L := lowCouple (sobolev Ω r)
  by_cases he : d ≤ 1
  · have hh : d ∈ Ioc (0:ℝ) 1 := ⟨hp,he⟩
    have hs := amount B hh
    have a := scaled_density (radius_pos B hh)
    let y := trial B (d/length B) a.toKernel u
    have hy := trial_member B (show d/length B < 1 by linarith [hs.2]) a.toKernel u
    apply (L.trial_le u hy d).trans
    change ‖u-y‖^2+d^2*(‖y‖+‖grad Ω y‖)^2 ≤ _
    have hg := squares (norm_nonneg _) (norm_nonneg _) (trial_mass B hs a u)
      (trial_gradient B hs a.toKernel u)
    have h₀ := mul_le_mul_of_nonneg_left hg (sq_nonneg d)
    linarith only [hm d hh u,h₀,hu d hh u,hv d hh u]
  have hn : 0 ≤ pairs u d := integral_nonneg ((intrinsic u).nonneg)
  apply (L.trial_le u L.high.zero_mem d).trans
  change ‖u-0‖^2+d^2*firstNorm (0 : Velocity Ω)^2 ≤ _
  simp [firstNorm]
  exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)) (by positivity)

/-- Upper interpolation estimate on the actual polygon. The fields have
no trace condition, even at and above the half-order threshold. -/
theorem polygon_budget (Ω : Polygon) (hr : r ∈ Ioo (0:ℝ) 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ u ∈ (sobolev Ω r).low.space, (lowCouple (sobolev Ω r)).Budget u r
      (A*(sobolev Ω r).low.size u) := by
  obtain ⟨B⟩ := Ω.radii
  obtain ⟨C,hc,h⟩ := polygon_trial B
  have hp := hr.1
  refine ⟨Real.sqrt ((8+1)*normal r+C*(2+2*r)⁻¹),Real.sqrt_nonneg _,?_⟩
  intro u hu
  obtain ⟨hi,he⟩ := pairs_integral hp (u := u) hu
  refine integrate hr (by norm_num : (0:ℝ) ≤ 8+1) hc (by positivity)
    (norm_nonneg u) (norm_nonneg _) hi he ?_
  intro d hd
  apply weighted_bound hd hc (integral_nonneg ((intrinsic u).nonneg)) _ (h r u d hd)
  apply ((lowCouple (sobolev Ω r)).trial_le u (Submodule.zero_mem _) d).trans
  change ‖u-0‖^2+d^2*firstNorm (0 : Velocity Ω)^2 ≤ _
  simp [firstNorm]

end Upper

end CNSAV.Domain
