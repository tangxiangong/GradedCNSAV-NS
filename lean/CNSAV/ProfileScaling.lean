import CNSAV.CompressedProfile

/-! Two-dimensional scalings of the actual mass classes.
The transport pairing has one net power of radius before the
extra amplitudes of the initial velocity are inserted. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {c d : Plane} {r s : ℝ}

/-- Whole-plane mass of a fixed smooth compact representative. -/
noncomputable def planeSize {E : Type*} [NormedAddCommGroup E] (g : Plane → E) :=
  Real.sqrt (∫ x, ‖g x‖^2)

/-- Squared mass in the domain is computed on the entire plane
for a compactly supported representative. -/
theorem Test.mass_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : Plane → E} (hg : Test Ω g) : ‖hg.mass‖^2=∫ x, ‖g x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,rep_pair]
  apply integral_congr_ae
  filter_upwards [hg.representative] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

variable (hf : Profile f) (hr : 0 < r) (hc : ball c r ⊆ Ω.region)
include hf hr hc

/-- Mass is proportional to the disk radius. -/
theorem Profile.mass : ‖(hf.test hr hc).mass‖=r*planeSize f := by
  rw [← Real.sqrt_sq (norm_nonneg _),(hf.test hr hc).mass_sq]
  change Real.sqrt (∫ x, ‖f (localPoint c r x)‖^2)=_
  rw [disk_integral (fun y => ‖f y‖^2) c hr,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]
  rfl

/-- Dirichlet scaling is invariant in dimension two. -/
theorem Profile.dirichlet : ‖grad Ω (hf.test hr hc).mass‖=planeSize (jacobian f) := by
  rw [(hf.test hr hc).grad,← Real.sqrt_sq (norm_nonneg _),(hf.test hr hc).jacobian.mass_sq]
  simp_rw [hf.compressed_gradient,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [integral_const_mul,disk_integral (fun y => ‖jacobian f y‖^2) c hr,
    ← mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'),one_mul]
  rfl

/-- A rescaled test belongs to the continuous constrained space. -/
theorem Profile.free (hd : TraceDensity Ω) : (hf.test hr hc).mass ∈ Domain.free Ω :=
  (hf.test hr hc).free hd (hf.compressed_solenoidal c r)

/-- Before the large amplitudes are inserted the local pairing
gains one factor of radius. -/
theorem Profile.pair (hk : Profile k) (hd : TraceDensity Ω) :
    weakLoad (hf.test hr hc).mass (hf.test hr hc).mass (hk.test hr hc).mass=
      r*profilePair f k := by
  have a := hf.test hr hc
  have b := hk.test hr hc
  rw [← advect_weak hd (a.finite 0) (hf.free hr hc hd) a.dir b.dir (core_gradient b.member),
    rep_pair]
  have he := advect_rep (a.finite 0) a.mass
  rw [a.grad] at he
  have hi (x : Plane) : ⟪multiply (compress c r f x) (jacobian (compress c r f) x),
      compress c r k x⟫=r⁻¹*⟪multiply (f (localPoint c r x)) (jacobian f (localPoint c r x)),
        k (localPoint c r x)⟫ := by
    rw [hf.compressed_gradient]
    change ⟪action (f (localPoint c r x)) (r⁻¹ • jacobian f (localPoint c r x)),_⟫=_
    rw [map_smul,real_inner_smul_left]
    rfl
  calc
    _ = ∫ x, r⁻¹*⟪multiply (f (localPoint c r x)) (jacobian f (localPoint c r x)),
          k (localPoint c r x)⟫ := by
      apply integral_congr_ae
      filter_upwards [he,a.representative,b.representative,a.jacobian.representative]
        with x h₁ h₂ h₃ h₄
      rw [h₁,h₂,h₃,h₄,hi]
    _ = _ := by
      rw [integral_const_mul,disk_integral
        (fun x => ⟪multiply (f x) (jacobian f x),k x⟫) c hr,← mul_assoc,
        inv_mul_eq_div,sq,mul_self_div_self]
      rfl

end CNSAV.Domain
