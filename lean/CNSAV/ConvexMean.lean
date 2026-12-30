import CNSAV.HalfOscillation
import CNSAV.MassVariance
import CNSAV.WeakLemma

/-! Poincaré's inequality for normalized scalar pressures on every bounded convex polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
open InteriorZoom

/-- Variance bound on the whole scalar H¹ space. The approximants
are allowed to have a nonzero mean at every finite index. -/
theorem pressure_variance (hp : p ∈ scalarFirst Ω false) :
    2*(area Ω).real univ*‖p‖^2-2*⟪constantOne Ω,p⟫^2 ≤
      8*(area Ω).real univ*(diam Ω.region)^2*‖gradQ Ω p‖^2 := by
  obtain ⟨B⟩ := Ω.radii
  have hu := approx_limit B p
  have hv := factor_limit.smul (approx_limit B (gradQ Ω p))
  rw [one_smul] at hv
  have hm := (tendsto_const_nhds (x := constantOne Ω)).inner (𝕜 := ℝ) hu
  apply le_of_tendsto_of_tendsto'
    (((hu.norm.pow 2).const_mul (2*(area Ω).real univ)).sub ((hm.pow 2).const_mul 2))
    ((hv.norm.pow 2).const_mul (8*(area Ω).real univ*(diam Ω.region)^2))
  intro n
  have he : (factor n • approx B n (gradQ Ω p) : Velocity Ω) =ᵐ[area Ω]
      nabla (smooth B.center B.a n (spread Ω ℝ p)) := by
    filter_upwards [Lp.coeFn_smul (factor n) (approx B n (gradQ Ω p)),
      approx_ae B n (gradQ Ω p),ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet]
      with x hs hm hx
    rw [hs,Pi.smul_apply,hm,approx_gradient B hp n hx]
  rw [← mass_variance (approx_ae B n p),mass_square_ae he]
  exact double_cost Ω (regular B.center B.pos n _)

/-- The zero-mean mass is bounded by twice the diameter times the
gradient norm, with a constant valid on the original polygon. -/
theorem normalized_bound (hp : p ∈ (pressure Ω).space) :
    ‖p‖ ≤ 2*diam Ω.region*‖gradQ Ω p‖ := by
  have hi := pressure_variance hp.1
  rw [integral_one,meanZero_iff.mp hp.2] at hi
  have hd := diam_nonneg (s := Ω.region)
  apply (sq_le_sq₀ (norm_nonneg p) (by positivity)).mp
  apply le_of_mul_le_mul_left _ (area_positive Ω)
  linarith only [hi]

/-- Sum-norm pressure Poincaré estimate at every admissible upper bound. -/
theorem mean_poincare (hC : 1+2*diam Ω.region ≤ C) : MeanPoincare Ω C := by
  intro p hp
  change ‖p‖+‖gradQ Ω p‖ ≤ _
  exact (add_le_add (normalized_bound hp) le_rfl).trans (by
    rw [add_comm,← one_add_mul]
    exact mul_le_mul_of_nonneg_right hC (norm_nonneg _))

/-- Weak scalar potential on the fixed polygon. The range estimate
and the compact solenoidal tests are both constructed here. -/
theorem potential (Ω : Polygon) : PotentialLemma Ω :=
  (mean_poincare (Ω := Ω) le_rfl).potential (solenoidal_density Ω)

end CNSAV.Domain
