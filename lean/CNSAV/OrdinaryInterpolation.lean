import CNSAV.GradientClass
import CNSAV.VariationalStokes

/-! Interpolation on unrestricted integer Sobolev spaces before imposing no slip. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
open Scale

/-- Full H², with interior derivatives and no boundary conditions. -/
noncomputable def fullSecond (Ω : Polygon) : Submodule ℝ (Velocity Ω) :=
  first Ω ⊓ ⨅ j : Fin 2, (first Ω).comap (derivative Ω j)

/-- The unrestricted couple (H¹,H²) with the sum norms. -/
noncomputable def ordinaryCouple (Ω : Polygon) : Couple (Velocity Ω) :=
  ⟨fullSecond Ω,firstNorm,strongNorm⟩

/-- Classical real interpolation at nonintegral order on a Lipschitz
domain, and the finite critical Sobolev embedding. These estimates
use arbitrary fields and full integer norms. See McLean (2000),
Chapter 3, and Adams–Fournier (2003), Chapter 7. -/
structure OrdinaryInterpolation (Ω : Polygon) (r C : ℝ) : Prop where
  /-- From the intrinsic double integral to the K integral. -/
  upper : ∀ v ∈ (sobolev Ω r).low.space,
    (lowCouple (sobolev Ω r)).Budget v r (C*(sobolev Ω r).low.size v)
  /-- The converse bound with no boundary condition. -/
  lower : ∀ v b, 0 ≤ b → (lowCouple (sobolev Ω r)).Budget v r b →
    v ∈ (sobolev Ω r).low.space ∧ (sobolev Ω r).low.size v ≤ C*b
  /-- The order-shifted interpolation estimate on H¹. -/
  higher : ∀ v ∈ first Ω, ∀ b, 0 ≤ b → (ordinaryCouple Ω).Budget v r b →
    v ∈ (sobolev Ω r).high.space ∧ (sobolev Ω r).high.size v ≤ C*b
  /-- Membership as well as embedding at the finite critical exponent. -/
  embedding : ∀ v ∈ (sobolev Ω r).low.space,
    v ∈ finiteAt Ω Plane (1-r) ∧ normAt (1-r) v ≤ C*(sobolev Ω r).low.size v

/-- On the no-slip space the lower endpoint is controlled by the gradient. -/
theorem Poincare.first (pc : Poincare Ω C) (hv : v ∈ dir Ω) :
    firstNorm v ≤ (1+C)*‖grad Ω v‖ := by
  unfold firstNorm
  linarith only [pc _ hv]

/-- Every admissible high trial is an unrestricted trial as well.
The comparison is made before taking either infimum. -/
theorem unrestricted_budget (pc : Poincare Ω C) (hc : 1 ≤ C) (hv : v ∈ dir Ω)
    {b : ℝ} (hb : (highCouple (fields hs)).Budget v r b) :
    (ordinaryCouple Ω).Budget v r ((1+C)*b) := by
  have h₀ : 0 < C := zero_lt_one.trans_le hc
  apply hb.transfer (by positivity)
  intro d _ w hw
  have h : w ∈ strong Ω := hw
  refine ⟨w,⟨dir_first _ h.1,h.2⟩,?_⟩
  apply Couple.cost_le
  · exact (firstClass Ω).nonneg _
  · exact (norm_nonneg w).trans (strong_lower _)
  · exact pc.first ((dir Ω).sub_mem hv h.1)
  · exact le_mul_of_one_le_left ((norm_nonneg w).trans (strong_lower _)) (by linarith)

/-- Recover the interpolation assumptions used in the discrete proof
with their dependence on the ordinary and Poincaré constants. -/
theorem OrdinaryInterpolation.no_slip (i : OrdinaryInterpolation Ω r C)
    (pc : Poincare Ω C) (hc : 1 ≤ C) (ha : C*(1+C) ≤ A)
    (hr : r ∈ Ioo (0:ℝ) 1) (hs : strong Ω ≤ bounded Ω) :
    Interpolation (fields hs) (sobolev Ω r) r A := by
  have h : 1+C ≤ A := (le_mul_of_one_le_left (by linarith) hc).trans ha
  have hh : C ≤ A := by linarith
  have hc' := zero_le_one.trans hc
  refine ⟨hc.trans hh,hr,fun _ hx => ⟨dir_first _ hx,(pc.first hx).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩,fun _ _ =>
    le_add_of_nonneg_right (norm_nonneg _),?_,?_,?_,?_⟩
  · intro z hz
    have hv := (sobolev Ω r).low.nonneg z
    exact ⟨(i.upper _ hz).1,(i.upper _ hz).2.trans
      (pow_le_pow_left₀ (mul_nonneg hc' hv) (mul_le_mul_of_nonneg_right hh hv) 2)⟩
  · intro z b hb ht
    obtain ⟨hm,he⟩ := i.lower z b hb ht
    exact ⟨hm,he.trans (mul_le_mul_of_nonneg_right hh hb)⟩
  · intro z hz b hb ht
    have hx : z ∈ strong Ω := hz
    obtain ⟨hm,he⟩ := i.higher _ (dir_first _ hx.1) _ (by positivity)
      (unrestricted_budget pc hc hx.1 ht)
    rw [← mul_assoc] at he
    exact ⟨hm,he.trans (mul_le_mul_of_nonneg_right ha hb)⟩
  · exact fun z hz => (i.embedding z hz).2.trans (mul_le_mul_of_nonneg_right hh
      ((sobolev Ω r).low.nonneg _))

end CNSAV.Domain
