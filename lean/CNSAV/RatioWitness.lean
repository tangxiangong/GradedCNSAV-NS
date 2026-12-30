import CNSAV.MixedPairing
import CNSAV.MixedApproximation
import CNSAV.InfSup
import CNSAV.InteriorDensity
import CNSAV.WeakParts

/-! The physical divergence quotient and extraction of an inf-sup bound from one nonzero test. -/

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

/-- An affine test belongs to both mixed velocity spaces. -/
theorem contains (e : Element) (hp : PiecePoly mesh 1 (rep v)) :
    VelocityShape mesh e (rep v) := by
  cases e with
  | taylorHood => exact hp.mono (by decide)
  | mini =>
    intro i j
    obtain ⟨φ,hφ,he⟩ := hp i j
    exact ⟨φ,0,hφ,by simpa using he⟩

/-- Reversing the sign of a test does not change its membership. -/
theorem reverse (hp : VelocityShape mesh e (rep v)) : VelocityShape mesh e (rep (-v)) := by
  let s := sampled (grad Ω)
  have h := s.combine_velocity (s.zero_velocity mesh e) (u := 0) (v := v) hp (-1)
  simpa [coordinates] using h

/-- Cauchy–Schwarz and the two diagonal entries bound every ratio,
including the totalized quotient at a zero denominator. -/
theorem ratios_bounded (mesh : Triangulation Ω n h A) (e : Element) (q : Scalar Ω) :
    BddAbove (ratios mesh e q) := by
  refine ⟨2,?_⟩
  rintro _ ⟨v,_,_,_,rfl⟩
  by_cases hh : ‖grad Ω v‖*‖q‖=0
  · simp [hh]
  apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hh))).mpr
  rw [← mul_assoc]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (trace_bound (grad Ω v)) (norm_nonneg _))

/-- A positive pairing witnesses both nonvanishing conditions in the
quotient and yields the reciprocal of the cost coefficient. -/
theorem witness (hv : v ∈ dir Ω) (hp : VelocityShape mesh e (rep v))
    (hc : 0 < C) (ha : 0 < ⟪divergence Ω v,q⟫)
    (hb : ‖grad Ω v‖*‖q‖ ≤ C*⟪divergence Ω v,q⟫) : 1/C ≤ sSup (ratios mesh e q) := by
  have ht := real_inner_le_norm (divergence Ω v) q
  have he := lt_of_lt_of_le ha (ht.trans (mul_le_mul_of_nonneg_right
    (trace_bound (grad Ω v)) (norm_nonneg _)))
  rw [mul_assoc] at he
  have hd : 0 < ‖grad Ω v‖*‖q‖ := pos_of_mul_pos_right he zero_le_two
  have hn : v ≠ 0 := by
    rintro rfl
    simp at ha
  apply le_trans _ (le_csSup (ratios_bounded mesh e q)
    (show ⟪divergence Ω v,q⟫/(‖grad Ω v‖*‖q‖) ∈ ratios mesh e q from ⟨v,hv,hp,hn,rfl⟩))
  rw [div_le_div_iff₀ hc hd,one_mul,mul_comm _ C]
  exact hb

/-- Pressure testing in the exact zero-trace graph, using the proved density of
compactly supported smooth tests. -/
theorem by_parts (hq : AffineScalar mesh q) (hv : v ∈ dir Ω) :
    ⟪divergence Ω v,q⟫= -⟪gradQ Ω q,v⟫ := by
  rw [pressure_parts (trace_density Ω) hq.1 hv,neg_neg,real_inner_comm]

end Mixed

end CNSAV.Domain
