import CNSAV.SpectralPair
import CNSAV.BesselGrowth

/-! Fourier inversion for the real components and the Hermitian symmetry of their weighted amplitudes. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}
variable {F H : Fin 2 → SchwartzMap Plane ℂ} {u : Plane → Plane} {i : Fin 2}

/-- Fourier transform in the Schwartz space. -/
noncomputable def amplitude (f : SchwartzMap Plane ℂ) :=
  SchwartzMap.fourierTransformCLE ℂ f

/-- Pointwise inversion on Schwartz inputs in the forward-first order. -/
theorem invert (f : SchwartzMap Plane ℂ) : back (amplitude f)=f :=
  ContinuousLinearEquiv.symm_apply_apply _ _

/-- Hermitian amplitudes acquire complex conjugation upon frequency reflection. -/
def Hermitian (f : SchwartzMap Plane ℂ) : Prop := ∀ ξ, f (-ξ)=conj (f ξ)

/-- Real-valued inputs have Hermitian transforms. -/
theorem hermitian (he : ∀ t, f t=(φ t : ℂ)) : Hermitian (amplitude f) := by
  intro ξ
  simp only [amplitude,SchwartzMap.fourierTransformCLE_apply,forward_eq,← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  rw [inner_neg_right,neg_neg,map_mul,wave_neg,starRingEnd_self_apply,he,Complex.conj_ofReal]

/-- The real even symbol preserves Hermitian symmetry. -/
theorem Hermitian.times (h : Hermitian f) (ha : a ≤ 1) :
    Hermitian (Potential.times ha f) := by
  intro ξ
  rw [times_apply,times_apply,map_mul,Complex.conj_ofReal,h ξ,symbol,norm_neg,symbol]

/-- Opposite frequencies give conjugate inverse integrands, so no imaginary
part is lost by the real cosine representation. -/
theorem Hermitian.real (h : Hermitian f) (z : Plane) :
    ((back f z).re : ℂ)=back f z := by
  rw [← Complex.conj_eq_iff_re,back_eq,inverse_eq,← integral_conj,
    ← integral_neg_eq_self (fun ξ => wave ⟪z,ξ⟫*f ξ)]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [inner_neg_right,wave_neg,h ξ,map_mul]

/-- Pointwise complexification of a coordinate of a smooth compact velocity. -/
noncomputable def test (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (j : Fin 2) : SchwartzMap Plane ℂ :=
  (show HasCompactSupport (fun z => (u z j : ℂ)) from IsCompact.of_isClosed_subset hc
    (isClosed_tsupport _) (support_under (by intro z hz; simp [hz]))).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp ((contDiff_piLp _).mp hu j))

/-- A real test coordinate is recovered without any change of representative. -/
theorem test_apply (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (j : Fin 2) (z : Plane) :
    test hu hc j z=(u z j : ℂ) := rfl

/-- The Fourier amplitudes of a compact smooth representative realize the
original vector in the sense of equivalence classes. -/
theorem from_test (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (he : v =ᵐ[volume] u) :
    Represents v (fun j => amplitude (test hu hc j)) := by
  filter_upwards [he] with z hz
  intro j
  rw [invert,hz,test_apply]

end Potential

end CNSAV.Domain
