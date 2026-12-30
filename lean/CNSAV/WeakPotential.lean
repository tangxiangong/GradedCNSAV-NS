import CNSAV.StreamTrace
import CNSAV.IntegerNorms

/-! A normalized weak Helmholtz decomposition for arbitrary mass data. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {p : Scalar Ω} {A : ℝ} {L U : ClassNorm (Velocity Ω)}
    {hs : strong Ω ≤ bounded Ω}

/-- Zero distributional curl on the open polygon. The scalar
test is compactly supported, with no restriction on the vector trace. -/
def CurlFree (u : Velocity Ω) :=
  ∀ φ, ∀ hφ : Test Ω φ, ⟪u,rotation Ω (gradQ Ω hφ.mass)⟫=0

/-- Weak Poincaré lemma for an L² field on a simply connected
Lipschitz polygon, in the form of Girault and Raviart (1986), I.2. -/
def PotentialLemma (Ω : Polygon) :=
  ∀ u : Velocity Ω, CurlFree u → ∃ p, ScalarGrad false p u

/-- Scalar Poincaré inequality after normalization by the mean.
The cost is the sum of the mass and gradient norms. -/
def MeanPoincare (Ω : Polygon) (A : ℝ) :=
  ∀ p ∈ (pressure Ω).space, (pressure Ω).cost p ≤ A*‖gradQ Ω p‖

/-- Normalize the weak potential without changing its gradient. -/
theorem PotentialLemma.normalized (a : PotentialLemma Ω) (h : CurlFree u) :
    ∃ p ∈ (pressure Ω).space, gradQ Ω p=u := by
  obtain ⟨q,hq⟩ := a u h
  obtain ⟨p,hp,he⟩ := normalize ⟨_,hq⟩
  exact ⟨p,hp,he.trans ((scalarGradient Ω false).eval hq)⟩

/-- Decomposition and Neumann variational equation for every L² velocity. -/
theorem PotentialLemma.decompose (a : PotentialLemma Ω) (hd : TraceDensity Ω)
    (u : Velocity Ω) : ∃ p ∈ (pressure Ω).space, u=helm Ω u+gradQ Ω p ∧
      ∀ q ∈ scalarFirst Ω false, ⟪gradQ Ω p,gradQ Ω q⟫=⟪u,gradQ Ω q⟫ := by
  have h : CurlFree (u-helm Ω u) := by
    intro φ hφ
    have hr := rotated_free (q := hφ.mass) hd ⟨_,hφ.scalar_grad true⟩
    rw [inner_sub_left,helm_symmetric,helm_fixed.mpr hr,sub_self]
  obtain ⟨p,hp,he⟩ := a.normalized h
  refine ⟨p,hp,by rw [he,add_sub_cancel],?_⟩
  intro q hq
  rw [he,inner_sub_left,free_iff.mp (helm_mem u) q hq,sub_zero]

/-- Uniqueness among mean-zero H¹ solutions of the Neumann equation. -/
theorem MeanPoincare.unique (m : MeanPoincare Ω A)
    (hp : p ∈ (pressure Ω).space) (hq : q ∈ (pressure Ω).space)
    (h : ∀ z ∈ scalarFirst Ω false, ⟪gradQ Ω p,gradQ Ω z⟫=⟪gradQ Ω q,gradQ Ω z⟫) :
    p=q := by
  have hh := (pressure Ω).space.sub_mem hp hq
  have h₁ : gradQ Ω (p-q)=0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    nth_rw 1 [map_sub]
    rw [inner_sub_left,h _ hh.1,sub_self]
  have h₂ : ‖p-q‖+‖gradQ Ω (p-q)‖ ≤ A*‖gradQ Ω (p-q)‖ := m _ hh
  rw [h₁,norm_zero,add_zero,mul_zero] at h₂
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h₂)

/-- Weak and strong interpretations of the scalar curl agree on H¹. -/
theorem curl_test {φ : Plane → ℝ} (hφ : Test Ω φ) (hu : u ∈ first Ω) :
    ⟪u,rotation Ω (gradQ Ω hφ.mass)⟫= -⟪hφ.mass,curl Ω u⟫ := by
  rw [component_pair,Fin.sum_univ_two,rotation_zero,rotation_one,inner_neg_right,
    real_inner_comm,real_inner_comm (coord Ω 0 (gradQ Ω hφ.mass)),hφ.direction,hφ.direction,
    curl,LinearMap.comp_apply,LinearMap.sub_apply,inner_sub_right,
    (grad_spec hu 1 0).parts,(grad_spec hu 0 1).parts]
  ring

/-- A curl-free H¹ field has a normalized H² potential with a
bound obtained from the scalar, mean-zero Poincaré inequality. -/
theorem PotentialLemma.regular (a : PotentialLemma Ω) (m : MeanPoincare Ω A)
    (ha : 1 ≤ A) (hu : u ∈ first Ω) (hc : curl Ω u=0) :
    ∃ p ∈ second Ω ⊓ meanZero Ω, gradQ Ω p=u ∧ secondNorm p ≤ A*firstNorm u := by
  obtain ⟨p,hp,he⟩ := a.normalized (u := u) (by
    intro φ hφ
    rw [curl_test hφ hu,hc,inner_zero_right,neg_zero])
  have h : ‖p‖+‖gradQ Ω p‖ ≤ A*‖gradQ Ω p‖ := m p hp
  refine ⟨p,⟨⟨hp.1,show gradQ Ω p ∈ first Ω from he.symm ▸ hu⟩,hp.2⟩,he,?_⟩
  rw [he] at h
  rw [secondNorm,he,firstNorm,mul_add]
  linarith only [h,le_mul_of_one_le_left (norm_nonneg (grad Ω u)) ha]

end CNSAV.Domain
