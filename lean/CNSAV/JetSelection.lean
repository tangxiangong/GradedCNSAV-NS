import CNSAV.StationaryLimit
import CNSAV.TaylorLimit

/-! Strong mass limits and continuous Stokes representations for all time derivatives of mixed Galerkin trajectories. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
namespace GalerkinLimit
variable {L : ℕ → Level Ω A e} {w : ∀ n, MixedPath (L n) x}
    {j n : ℕ} {s t u v : ℝ} {y z : Velocity Ω} {U : ℕ → ℝ → Velocity Ω}
variable (a : ClassicalEstimates Ω κ r C) (b : FamilyBounds B κ β C M A)
    (p : Refinement L) (m : ∀ n, (L n).Analysis K r)

/-- The j-th ordinary derivative on every physical level, viewed in
the original Hilbert space, including j=0. -/
noncomputable def sample (w : ∀ n, MixedPath (L n) x) (j n : ℕ) (s : ℝ) : Velocity Ω :=
  (L n).space.mass.subtypeL (iteratedDeriv j (w n).velocity s)

/-- The corresponding positive discrete Stokes image. -/
noncomputable def stiffness (w : ∀ n, MixedPath (L n) x) (j n : ℕ) (s : ℝ) : Velocity Ω :=
  stokesOperator (L n).space.identify (iteratedDeriv j (w n).velocity s)

/-- Differentiation commutes with the isometric inclusion on each level. -/
theorem sample_derivative (w : ∀ n, MixedPath (L n) x) (j n : ℕ) (s : ℝ) :
    HasDerivAt (sample w j n) (sample w (j+1) n s) s :=
  (L n).space.mass.subtypeL.hasFDerivAt.comp_hasDerivAt s ((w n).flow.derivative j s)

/-- The same limit operation is used for all orders and all times.
Continuity at zero is handled separately by the comparison with a fixed test. -/
noncomputable def selected (w : ∀ n, MixedPath (L n) x) (j : ℕ) (s : ℝ) :=
  limUnder (along : Filter ℕ) (fun n => sample w j n s)

include a b p m in
/-- The strong limit lies in the range of the continuous Stokes inverse.
The selected right-hand side retains the time weight of its discrete images. -/
theorem select_jet (w : ∀ n, MixedPath (L n) x) (j : ℕ) (ht : 0 < t) :
    Tendsto (fun n => sample w j n t) (along : Filter ℕ) (𝓝 (selected w j t)) ∧
      ∃ z, selected w j t=K z ∧
        t^j*t*‖z‖ ≤ Flow.pointCap j (meshCost r A B.b) (‖x‖^2) := by
  let c := Flow.pointCap j (meshCost r A B.b) (‖x‖^2)
  have hb (n) : ‖stiffness w j n t‖ ≤ c/(t^j*t) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact ((w n).all_orders a b (m n) j t ht).2.2
  obtain ⟨z,hz,hs⟩ := inverse_limit (inverse_compact p m) (m 0).mesh.elliptic.inverse
    (resolver_limit p m) hb
  have he : Tendsto (fun n => sample w j n t) (along : Filter ℕ) (𝓝 (K z)) :=
    hs.congr fun n => resolver_image (L n) (iteratedDeriv j (w n).velocity t)
  have ha : Tendsto (fun n => sample w j n t) (along : Filter ℕ) (𝓝 (selected w j t)) :=
    tendsto_nhds_limUnder ⟨_,he⟩
  refine ⟨ha,z,tendsto_nhds_unique ha he,?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp hz

end GalerkinLimit

end CNSAV.Domain
