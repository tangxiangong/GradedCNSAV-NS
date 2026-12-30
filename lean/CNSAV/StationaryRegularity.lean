import CNSAV.EllipticShift

/-! Derivation of pressure regularity and the mixed stationary estimate from qualitative velocity regularity alone. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
variable {p q : Scalar Ω} {G : MatrixField Ω}
namespace Stationary

/-- Identify the pressure recovered by inf-sup with the normalized
Helmholtz potential of the residual. This yields its H¹ regularity
and the exact strong pressure gradient. -/
theorem pressure_gradient (h : Stokes x u) (hu : u ∈ strong Ω) (hp : p ∈ meanZero Ω)
    (he : ∀ v ∈ dir Ω, ⟪grad Ω u,grad Ω v⟫=⟪x,v⟫+⟪p,divergence Ω v⟫) :
    p ∈ (pressure Ω).space ∧ gradQ Ω p=x+laplace Ω u := by
  have hd := trace_density Ω
  have hr : helm Ω (x+laplace Ω u)=0 := by
    apply residual_zero
    intro v hv hf
    have ht := h.test v hv hf
    rw [laplace_parts hd hu hv,inner_neg_left] at ht
    rw [inner_add_left]
    linarith only [ht]
  obtain ⟨q,hq,hg,_⟩ := (potential Ω).decompose hd (x+laplace Ω u)
  rw [hr,zero_add] at hg
  have eq : p=q := by
    apply (pressure_exists h).unique ⟨hp,he⟩
    refine ⟨hq.2,?_⟩
    intro v hv
    rw [← neg_inj,neg_add,← pressure_parts hd hq.1 hv,← hg,inner_add_left,
      laplace_parts hd hu hv,inner_neg_left]
    ring
  exact eq.symm ▸ And.intro hq hg.symm

/-- On the convex polygon the mixed stationary estimate follows from
weak solvability, the velocity shift, closed graphs and the proved
mean-zero Poincaré inequality. All bounds precede mesh choice. -/
theorem VelocityShift.regularity (h : VelocityShift Ω) : ∃ A, StokesRegularity Ω A := by
  obtain ⟨K,hK⟩ := mixed Ω
  have hs (x : Velocity Ω) : K x ∈ strong Ω := by
    obtain ⟨hv,p,hp,hd,he⟩ := hK x
    exact h _ _ _ (no_slip_iff.mpr hv.boundary) (meanZero_iff.mp hp) hd
      (fun _ h' => he _ (no_slip_iff.mp h'))
  obtain ⟨A,_,ha⟩ := velocity_bound K hs
  let M := 1+2*diam Ω.region
  have hm : 0 ≤ M := add_nonneg zero_le_one (mul_nonneg (by norm_num) diam_nonneg)
  refine ⟨A+M*(1+A),?_⟩
  intro x
  obtain ⟨hv,p,hp,hd,he⟩ := hK x
  obtain ⟨hq,hg⟩ := pressure_gradient hv (hs x) hp he
  refine ⟨_,hs x,p,hq,hd,he,?_⟩
  have hb := mean_poincare (Ω := Ω) le_rfl p hq
  rw [hg] at hb
  rw [add_mul,mul_assoc,one_add_mul A ‖x‖]
  exact add_le_add (ha x) (hb.trans (mul_le_mul_of_nonneg_left
    ((norm_add_le x _).trans (add_le_add le_rfl ((laplace_bound _).trans (ha x)))) hm))

end Stationary

end CNSAV.Domain
