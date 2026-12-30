import CNSAV.SmoothConjugates
import CNSAV.DualPressure
import CNSAV.ScalarZoom

/-! Interior convolution and homothety preserve the two distributional conjugacy identities simultaneously. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {w z₀ : Scalar Ω} {i j : Fin 2} {ψ : Plane → ℝ}
    {R M D L K t₀ b d r : ℝ} {X Y : Whole ℝ} {S : Set Plane}
namespace Conjugacy
variable {θ : Plane → ℝ}
open InteriorZoom
variable {k : Plane → ℝ}

/-- Derivative of the mollified representative at a point with a full
buffer, expressed against the reflected scalar test in the original domain. -/
theorem derivative_pair (hk : Mollifier r k) (ht : Test Ω (fun z => k (x-z)))
    (q : Scalar Ω) (i : Fin 2) :
    fderiv ℝ (convolve k (spread Ω ℝ q)) x (axis i)= -⟪q,part i ht.mass⟫ := by
  rw [part,ht.direction,real_inner_comm,(ht.along _).pair]
  simp only [hk.toKernel.reflection_derivative,neg_mul,integral_neg,neg_neg]
  rw [hk.toKernel.derivative,convolve_swap]
  exact integral_congr_ae ((spread_ae q).mono fun _ e =>
    congrArg (fun v => fderiv ℝ k _ (axis i)*v) e)

/-- The same compact test computes all four derivatives of the pair. -/
theorem common_test (B : Radii Ω) (n : ℕ) (hx : x ∈ Ω.region) :
    ∃ θ, ∃ ht : Test Ω θ, ∀ (q : Scalar Ω) (i : Fin 2),
      nabla (InteriorZoom.smooth B.center B.a n (spread Ω ℝ q)) x i=
      -(factor n)*⟪q,part i ht.mass⟫ := by
  have hi : ball B.center (2*B.a) ⊆ interior Ω.region := by
    rw [Ω.isOpen.interior_eq]
    exact B.inside
  have hm := margin Ω.convex B.pos hi n hx
  rw [Ω.isOpen.interior_eq] at hm
  have a := scaled_density (radius_pos B.pos n)
  have ht := a.test_on hm
  refine ⟨_,⟨ht.1,ht.2.2⟩,?_⟩
  intro q i
  have hd := ((a.smoothing (spread Ω ℝ q)).differentiable (by simp) _).hasFDerivAt.comp x
    (zoom_fderiv B.center (factor n) x)
  rw [nabla_apply,InteriorZoom.smooth,hd.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul,
    derivative_pair a (show Test Ω _ from ⟨ht.1,ht.2.2⟩),mul_neg,neg_mul]

/-- The contracted smooth pair obeys the classical equations throughout Ω. -/
theorem Pair.regularized (hp : Pair p q) (B : Radii Ω) (n : ℕ) :
    SmoothPair Ω (InteriorZoom.smooth B.center B.a n (spread Ω ℝ p))
      (InteriorZoom.smooth B.center B.a n (spread Ω ℝ q)) := by
  refine ⟨regular _ B.pos _ _,regular _ B.pos _ _,?_,?_⟩ <;> intro x hx <;>
    obtain ⟨θ,ht,he⟩ := common_test B n hx
  · rw [he,he,hp.first ht.mass ⟨_,ht.scalar_grad true⟩]
  · rw [he,he,hp.second ht.mass ⟨_,ht.scalar_grad true⟩,mul_neg]

end Conjugacy

end CNSAV.Domain
