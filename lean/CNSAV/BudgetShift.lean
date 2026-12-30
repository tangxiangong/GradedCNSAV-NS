import CNSAV.MassVariance
import CNSAV.BudgetMass
import CNSAV.BudgetPolar
import CNSAV.InteriorTranslation
import CNSAV.VertexSlope
import CNSAV.TaylorFields
import CNSAV.OrdinaryInterpolation

/-! Overlap estimates for the quadratic real interpolation pair on the original polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric Scale
namespace Increment
variable {r d A C m : ℝ} {u v w : Velocity Ω} {j : Fin 2}
    {x y z : Plane} {f : Plane → Plane} {X Y : Whole Plane}

/-- Translating a whole-plane mass field preserves its squared norm. -/
theorem move_mass (X : Whole Plane) (z : Plane) :
    Integrable (fun x => ‖X (x+z)‖^2) ∧ (∫ x, ‖X (x+z)‖^2)=‖X‖^2 := by
  have hi := mass_integrable (Lp.memLp X)
  refine ⟨(measurePreserving_add_right volume z).integrable_comp_of_integrable hi,?_⟩
  rw [integral_add_right_eq_self (fun x => ‖X x‖^2),← l2_square (Lp.memLp X),Lp.toLp_coeFn]

/-- Every first difference is controlled by the mass, also for fields
for which only an L² equivalence class is available. -/
theorem rough (X : Whole Plane) (z : Plane) :
    Integrable (fun x => ‖X x-X (x+z)‖^2) ∧
      (∫ x, ‖X x-X (x+z)‖^2) ≤ 4*‖X‖^2 := by
  obtain ⟨hi,he⟩ := move_mass X z
  have hm := mass_integrable (Lp.memLp X)
  have hj : Integrable (fun x => ‖X x‖^2+‖X (x+z)‖^2) := hm.add hi
  have hv : MemLp (fun x => X (x+z)) 2 volume :=
    (Lp.memLp X).comp_measurePreserving (measurePreserving_add_right volume z)
  have hk : Integrable (fun x => ‖X x-X (x+z)‖^2) :=
    mass_integrable ((Lp.memLp X).sub hv)
  refine ⟨hk,(integral_mono hk (hj.const_mul 2) ?_).trans ?_⟩
  · intro x
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
    dsimp only
    nlinarith only [sq_nonneg (‖X x‖-‖X (x+z)‖)]
  · rw [integral_const_mul,integral_add hm hi,he,← l2_square (Lp.memLp X),Lp.toLp_coeFn]
    linarith

/-- With an unrestricted H¹ input only pairs internal to the domain
are compared. No trace information about its zero extension is needed. -/
theorem smooth_part (hw : w ∈ first Ω) (z : Plane) :
    (∫ x in overlap Ω z, ‖spread Ω Plane w x-spread Ω Plane w (x+z)‖^2) ≤
      ‖z‖^2*firstNorm w^2 := by
  obtain ⟨B⟩ := Ω.radii
  have hm : MemLp (rep (grad Ω w)) 2 (area Ω) := (rep_mem _).restrict _
  have ha (G : Tensor) : ‖action.flip G‖ ≤ ‖G‖ :=
    (action.flip.le_opNorm _).trans ((mul_le_mul_of_nonneg_right Vertex.action_bound
      (norm_nonneg _)).trans_eq (one_mul _))
  obtain ⟨G,hG,h⟩ := Taylor.lifted_map hm action.flip ha
  have hd : WeakDerivative Ω.region (spread Ω Plane w) G :=
    (gradient_weak hw).congr (ae_restrict_of_ae (spread_ae _).symm) hG.symm
  have he := mass_square_ae (rep_ae (grad Ω w)).symm
  rw [← he] at h
  refine (from_weak B hd z).2.trans (mul_le_mul_of_nonneg_left (h.trans ?_) (sq_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)) _

end Increment

end CNSAV.Domain
