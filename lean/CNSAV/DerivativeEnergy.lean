import CNSAV.LevelRates
import CNSAV.PhysicalProjection
import CNSAV.JetEnergy

/-! The squared Galerkin equation and the weighted derivative bound in physical norms. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
open Paper.Flow

/-- The unscaled differentiated equation, the gradient energy test and
the two weighted integrals at order j for a mixed velocity w up to T.
Their joint bound C includes the supremum over the open initial endpoint. -/
def MixedPath.DerivativeEnergy (w : MixedPath l x) (T : ℝ) (j : ℕ) (C : ℝ) : Prop :=
  let V := fun i => iteratedDeriv i w.velocity
  let Aₕ := stokesOperator l.space.identify
  let N := fun s => ∑ k ∈ Finset.range (j+1), (j.choose k : ℝ) •
    l.convection (V k s) (V (j-k) s)
  let G := fun s => ‖grad Ω (V j s : Velocity Ω)‖^2
  let Y := fun s => ‖V j s‖^2
  let D := fun s => ‖Aₕ (V j s)‖^2+‖V (j+1) s‖^2
  let M := fun s => s^(2*j)*Y s+s^(2*j+1)*G s
  let H := fun s => s^(2*j)*G s
  let F := fun s => s^(2*j+1)*D s
  0 < C ∧ (∀ s, ‖V (j+1) s+Aₕ (V j s)‖^2=‖N s‖^2 ∧
    HasDerivAt G (‖N s‖^2-D s) s) ∧
    IntervalIntegrable H volume 0 T ∧ IntervalIntegrable F volume 0 T ∧
    sSup (M '' Ioc 0 T)+(∫ s in (0:ℝ)..T, H s)+(∫ s in (0:ℝ)..T, F s) ≤ C

/-- Extract the exact physical bound at any derivative order from the
simultaneous induction. The same coefficient C bounds the two single
terms and the sum of all dissipation integrals through order j. -/
theorem MixedPath.derivative_energy (w : MixedPath l x) (hT : 0 < T) (j : ℕ)
    (b : Bounds l.space.identify w.velocity (j+1) T C) :
    w.DerivativeEnergy T j (3*C) := by
  simp only [MixedPath.DerivativeEnergy,l.gradient]
  exact ⟨mul_pos (by norm_num) (zero_lt_one.trans_le b.one),
    w.flow.squared_equation j,w.flow.derivative_estimate j hT b⟩

end CNSAV.Domain
