import CNSAV.InwardTrial
import CNSAV.PolygonAverage

/-! Integral error bound for the localized average and its signed derivative kernels. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
variable {B : Radii Ω} {u v : Velocity Ω} {z w : Plane} {j : Fin 2}

/-- The support is centered inside the domain and all displacements are intrinsic. -/
theorem trial_error (B : Radii Ω) (hd : d ∈ Ioc (0:ℝ) 1) (a : Kernel k) (u : Velocity Ω)
    (hm : 0 ≤ M) (hb : ∀ p, ‖k p‖ ≤ M)
    (hs : ∀ p, k p ≠ 0 → ‖p‖ ≤ B.a*(d/length B)) :
    ‖(∫ p, k p) • u - trial B (d/length B) a u‖^2 ≤ weight k*(M*pairs u d) := by
  have ht := trial_ae B (show d/length B < 1 by linarith [(amount B hd).2]) a u
  let v := (∫ p, k p) • u - trial B (d/length B) a u
  obtain ⟨hi,he⟩ := nearby_integral u d
  have hg : (∫ z, ‖v z‖^2 ∂area Ω) ≤ ∫ z, weight k*(M*nearby u d z) ∂area Ω := by
    refine integral_mono_ae (mass_integrable (Lp.memLp v))
      ((hi.const_mul M).const_mul _) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,ht,
      Lp.coeFn_sub ((∫ p, k p) • u) (trial B (d/length B) a u),
      Lp.coeFn_smul (∫ p, k p) u] with z hz h₁ h₂ h₃
    rw [show v z=_ from h₂,Pi.sub_apply,h₃,Pi.smul_apply,h₁]
    exact cap_bound a u hm hb (fun _ hn => inside B hd hz (hs _ hn))
  rw [← l2_square (Lp.memLp v),Lp.toLp_coeFn,integral_const_mul,integral_const_mul,he] at hg
  exact hg

end Upper

end CNSAV.Domain
