import CNSAV.SpreadGradient
import CNSAV.MassHolder

/-! Fourth powers on the polygon and on its zero extension. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l : Plane → ℝ} {X Y : Whole E}
variable {M H₀ D : ℝ}

/-- The reciprocal index one half corresponds to exactly four. -/
theorem index_half : index (1/2)=4 := by
  rw [index,ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,one_div]
  change 2*((ENNReal.ofReal 2)⁻¹)⁻¹=4
  norm_num

/-- Zero extension preserves the fourth power integral and its
finiteness. In particular this does not impose any trace on the input. -/
theorem spread_four {v : Mass Ω E} (hv : v ∈ finiteAt Ω E (1/2)) :
    Integrable (fun z => ‖spread Ω E v z‖^4) ∧
      (∫ z, ‖spread Ω E v z‖^4)=(normAt (1/2) v)^4 := by
  have hf : MemLp (spread Ω E v) (index (1/2)) volume := by
    exact ⟨Lp.aestronglyMeasurable _,by rw [spread_norm]; exact (finiteAt_iff.mp hv).2⟩
  rw [index_half] at hf
  have hi := MemLp.integrable_norm_pow (p := 4) (by simpa using hf :
    MemLp (spread Ω E v) (↑(4:ℕ)) volume) (by decide)
  refine ⟨hi,?_⟩
  rw [normAt,← spread_norm,index_half,hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num
  have h : 0 ≤ ∫ z, ‖spread Ω E v z‖^4 := integral_nonneg fun _ => by positivity
  rw [ENNReal.toReal_ofReal (by positivity),← Real.rpow_mul_natCast h]
  norm_num

end CNSAV.Domain
