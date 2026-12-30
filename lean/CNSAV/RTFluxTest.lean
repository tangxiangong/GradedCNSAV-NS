import CNSAV.RTReproduction
import CNSAV.SmoothFlux

/-! Extracting one endpoint coefficient by a divergence integral on the unit triangle. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e : Fin 3 → ℝ × ℝ} {L : Plane →L[ℝ] Plane}

/-- A test with just one active normal trace, equal to the reproducing kernel
for evaluation at the parameter `s`. -/
noncomputable def probe (j : Fin 3) (s : ℝ) :=
  edgeLift (fun i => if i=j then (kernel s 0,kernel s 1) else (0,0))

/-- Regularity of the fixed vector multiplier. -/
theorem probe_smooth (j : Fin 3) (s : ℝ) : ContDiff ℝ ∞ (probe j s) :=
  lift_smooth _

/-- The multiplier isolates the selected side, with no endpoint restriction on the test. -/
theorem probe_trace (j : Fin 3) (s : ℝ) (i : Fin 3) (t : ℝ) :
    trace (probe j s) i t=if i=j then kernel s t else 0 := by
  rw [trace,probe,lift_flux]
  split <;> simp [kernel]
  ring

/-- The multiplier paired with one observed component of the input. -/
noncomputable def trial (j : Fin 3) (s : ℝ) (f : Plane → Plane) (x : Plane) :=
  direction j (f x) • probe j s x

/-- A smooth vector field produces a smooth divergence test. -/
theorem trial_smooth (j : Fin 3) (s : ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (trial j s f) :=
  ((direction j).contDiff.comp hf).smul (probe_smooth _ _)

/-- The unit simplex regarded as an identity affine cell. -/
noncomputable def unitCell : Triangle := ⟨ContinuousLinearEquiv.refl ℝ Plane,0⟩

/-- There is no change of variables on this cell. -/
theorem unit_map (x : Plane) : unitCell.map x=x := by simp [unitCell,Triangle.map]

/-- The reference closed set is the cell of the identity affine frame. -/
theorem unit_cell : unitCell.cell=reference := by
  simp [Triangle.cell,show unitCell.map=id from funext unit_map]

/-- Its affine area factor equals one. -/
theorem unit_jac : unitCell.jac=1 := by
  rw [Triangle.jac,plane_det]
  simp [unitCell,axis]

/-- The physical outward flux specializes to the reference boundary trace. -/
theorem unit_flux (f : Plane → Plane) (j : Fin 3) :
    edgeFlux unitCell f j=∫ t in (0:ℝ)..1, trace f j t := by
  unfold edgeFlux
  simp_rw [Triangle.point_eq,Triangle.normal_dot,unit_map,unit_jac,one_mul]
  rfl

/-- All three edge integrals of the test field in one formula. -/
theorem trial_flux (f : Plane → Plane) (j : Fin 3) (s : ℝ) (i : Fin 3) :
    edgeFlux unitCell (trial j s f) i=if i=j then fit (trace f j) s else 0 := by
  have he (t) : trace (trial j s f) i t=
      direction j (f (refSide i t)) * (if i=j then kernel s t else 0) := by
    rw [← probe_trace,trace,trial,trace,← direction_apply i,map_smul,smul_eq_mul,direction_apply i]
  rw [unit_flux]
  simp_rw [he]
  by_cases hi : i=j
  · subst i
    simp [fit,trace,direction_apply,mul_comm]
  · simp [hi]

/-- The projected edge value is an integral entirely over the interior of the triangle. -/
theorem probe_integral (hf : ContDiff ℝ ∞ f) (j : Fin 3) (s : ℝ) :
    fit (trace f j) s=∫ x in interior reference, divPoint (trial j s f) x := by
  rw [← unit_cell,smooth_flux _ (trial_smooth _ _ hf)]
  simp [trial_flux]

end Raviart

end CNSAV.Domain
