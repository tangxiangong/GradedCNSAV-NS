import CNSAV.WeakTrajectory

/-! Pointwise energy and difference tests for two variational solutions, before time integration. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
namespace Energy
variable (a : Gagliardo Ω (1/2) C)

variable {d e : space Ω →L[ℝ] ℝ} {p q : space Ω}
include a

/-- The work of a single dual derivative is minus the squared
Dirichlet norm, including for an unbounded velocity. -/
theorem derivative_work (h : ∀ v : space Ω, d v+⟪p,v⟫+
    transport (mass Ω p) (mass Ω p) (mass Ω v)=0) :
    d p= -‖p‖^2 := by
  have he := h p
  rw [cancel a (member p) (member p).1,real_inner_self_eq_norm_sq] at he
  linarith only [he]

omit a in
private theorem comparison {C Y P Q S L M X B D E : ℝ}
    (h : S+L+B=0) (k : X+M+D=0) (ht : B-D=E) (he : L-M=Q^2)
    (hc : -E ≤ C^2*Y*Q*P) :
    2*(S-X) ≤ C^4*Y^2*P^2 := by
  linarith only [h,k,ht,he,hc,sq_nonneg (C^2*Y*P-Q),sq_nonneg Q]

/-- Testing both equations with the difference costs only the
Dirichlet energy of the first solution. -/
theorem derivative_difference
    (h : ∀ v : space Ω, d v+⟪p,v⟫+transport (mass Ω p) (mass Ω p) (mass Ω v)=0)
    (k : ∀ v : space Ω, e v+⟪q,v⟫+transport (mass Ω q) (mass Ω q) (mass Ω v)=0) :
    2*(d-e) (p-q) ≤ C^4*‖mass Ω p-mass Ω q‖^2*‖p‖^2 := by
  let y := mass Ω p-mass Ω q
  have hm := (dir Ω).sub_mem (member p).1 (member q).1
  have ha := holder a hm (mass Ω p) hm
  rw [← sq] at ha
  have hb := (neg_le_abs _).trans (ha.trans
    (mul_le_mul_of_nonneg_right (fourth a hm) (norm_nonneg _)))
  rw [← map_sub,gradient,gradient,map_sub (mass Ω)] at hb
  have hc : -transport y (mass Ω p) y ≤ C^2*‖y‖*‖p-q‖*‖p‖ := hb
  have hh := h (p-q)
  have hk := k (p-q)
  rw [map_sub (mass Ω)] at hh hk
  have ht := difference a (member p) (member q)
  have he := real_inner_self_eq_norm_sq (p-q)
  rw [inner_sub_left] at he
  rw [ContinuousLinearMap.sub_apply]
  change _ ≤ C^4*‖y‖^2*‖p‖^2
  exact comparison hh hk ht he hc

/-- Bound the two-solution increment by the work along the first
trajectory, given a mass bound for the difference at that time. -/
theorem derivative_compare (M : ℝ)
    (h : ∀ v : space Ω, d v+⟪p,v⟫+transport (mass Ω p) (mass Ω p) (mass Ω v)=0)
    (k : ∀ v : space Ω, e v+⟪q,v⟫+transport (mass Ω q) (mass Ω q) (mass Ω v)=0)
    (hm : ‖mass Ω p-mass Ω q‖^2 ≤ M) :
    2*(d-e) (p-q) ≤ -(C^4*M)*(d p) := by
  rw [derivative_work a h,neg_mul_neg]
  exact (derivative_difference a h k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity)) (sq_nonneg _))

end Energy

end CNSAV.Domain
