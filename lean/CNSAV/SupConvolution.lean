import CNSAV.KernelDifference
import CNSAV.PlaneMultiplication

/-! Essential-supremum contractivity for the actual plane mollifier, starting from an arbitrary bounded L² equivalence class. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {s : ℝ} {k : Plane → ℝ}

/-- The smooth representative satisfies the supremum bound at every
point, including points off the essential support of the input. -/
theorem Mollifier.point_bound (a : Mollifier s k) (hx : MemLp x ⊤ volume) (z : Plane) :
    ‖convolve k x z‖ ≤ planeLp 0 x := by
  have hb : ∀ᵐ t ∂volume, ‖x t‖ ≤ planeLp 0 x := by
    rw [planeLp,index_zero,eLpNorm_exponent_top]
    filter_upwards [enorm_ae_le_eLpNormEssSup x volume] with t h
    simpa using ENNReal.toReal_mono (show eLpNormEssSup x volume ≠ ⊤ from hx.2.ne) h
  rw [convolve_apply]
  apply (norm_integral_le_integral_norm _).trans
  have h : ∀ᵐ t ∂volume, ‖k t • x (z-t)‖ ≤ ‖k t‖*planeLp 0 x := by
    filter_upwards [(Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae hb]
      with t ht
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  have he := integral_mono_ae (a.at_point x z).norm (a.integrable.norm.mul_const _) h
  rw [integral_mul_const,show (∫ t, ‖k t‖)=1 from a.weight_one,one_mul] at he
  exact he

/-- Mollification preserves boundedness with coefficient one,
independently of the smoothing radius. -/
theorem Mollifier.sup_contract (a : Mollifier s k) (hx : MemLp x ⊤ volume) :
    MemLp (a.mass x) ⊤ volume ∧ planeLp 0 (a.mass x) ≤ planeLp 0 x := by
  have he : ∀ᵐ t ∂volume, ‖a.mass x t‖ ≤ planeLp 0 x := by
    filter_upwards [a.mass_ae x] with t ht
    rw [ht]
    exact a.point_bound hx t
  refine ⟨memLp_top_of_bound (Lp.aestronglyMeasurable _) _ he,?_⟩
  rw [planeLp,index_zero,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound he)).trans_eq (ENNReal.toReal_ofReal ENNReal.toReal_nonneg)

end CNSAV.Domain
