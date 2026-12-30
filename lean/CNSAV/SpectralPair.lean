import CNSAV.SpectralJump
import CNSAV.DisplacementClass

/-! Two-dimensional real mass and intrinsic seminorms from the two scalar inverse transforms. -/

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

/-- The two inverse transforms agree with a single representative of the real mass field. -/
def Represents (v : Whole Plane) (F : Fin 2 → SchwartzMap Plane ℂ) : Prop :=
  ∀ᵐ z ∂volume, ∀ j, (v z j : ℂ)=back (F j) z

/-- The Euclidean mass splits into exactly two complex component masses. -/
theorem Represents.mass (hv : Represents v F) :
    ‖v‖^2=massSq (F 0)+massSq (F 1) := by
  unfold massSq
  rw [← back_square,← back_square (F 1),← integral_add (finite_mass _) (finite_mass _),
    ← Lp.toLp_coeFn v (Lp.memLp v),l2_square]
  apply integral_congr_ae
  filter_upwards [hv] with z hz
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,← hz,Complex.norm_real]

/-- A translated Schwartz difference is square integrable for each fixed shift. -/
theorem gap_finite (f : SchwartzMap Plane ℂ) (p : Plane) :
    Integrable (fun z => ‖back f z-back f (z-p)‖^2) := by
  have h := (back f).memLp 2 volume
  exact mass_integrable (h.sub (h.comp_measurePreserving (measurePreserving_sub_right volume p)))

/-- Translation of the representative null set preserves the decomposition. -/
theorem Represents.shift (hv : Represents v F) (p : Plane) :
    Upper.modulus v p=gap (F 0) p+gap (F 1) p := by
  unfold Upper.modulus gap
  rw [← integral_add (gap_finite _ p) (gap_finite _ p)]
  apply integral_congr_ae
  filter_upwards [hv,(measurePreserving_sub_right volume p).quasiMeasurePreserving.ae hv]
    with z hz hp
  simp only [Upper.delta,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,PiLp.sub_apply,
    ← hz,← hp,← Complex.ofReal_sub,Complex.norm_real]

/-- The exact fractional identity puts the real vector field in the intrinsic class. -/
theorem Represents.jump (hv : Represents v F) (hr : r ∈ Ioo (0:ℝ) 1) :
    v ∈ (wholeLow r).space ∧
    ‖(jump_graph Plane volume r).map v‖^2=unitFactor r*(moment r (F 0)+moment r (F 1)) := by
  obtain ⟨h₀,e₀⟩ := spectral_jump hr (F 0)
  obtain ⟨h₁,e₁⟩ := spectral_jump hr (F 1)
  have hi : v ∈ (wholeLow r).space := by
    apply Upper.from_modulus
    simp_rw [hv.shift,add_div]
    exact h₀.add h₁
  refine ⟨hi,?_⟩
  rw [← (Upper.weighted hi).2]
  simp_rw [hv.shift,add_div]
  rw [integral_add h₀ h₁,e₀,e₁,mul_add]

end Potential

end CNSAV.Domain
