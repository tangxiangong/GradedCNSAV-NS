import CNSAV.JetSelection
import CNSAV.StrongStokes

/-! Positive-time H² bounds and differentiation for each order of the simultaneous Galerkin limits. -/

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

include a b p m

/-- Every selected jet is a strong no-slip solenoidal field at positive
time. The weighted H² estimate uses the same spatial regularity constant
at every time and the already proved discrete energy majorants. -/
theorem selected_regular (w : ∀ n, MixedPath (L n) x) (j : ℕ) (ht : 0 < t) :
    selected w j t ∈ stokesDomain Ω ∧
    t^j*t*strongNorm (selected w j t) ≤ A*Flow.pointCap j (meshCost r A B.b) (‖x‖^2) := by
  obtain ⟨_,z,hz,hb⟩ := select_jet a b p m w j ht
  have he := (m 0).mesh.elliptic
  rw [hz]
  refine ⟨⟨he.domain z,helm_fixed.mp (he.inverse.range z)⟩,?_⟩
  have hr : strongNorm (K z) ≤ A*‖z‖ := (he.continuous le_rfl).regularity z
  apply (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ t^j*t)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (zero_le_one.trans he.one)

/-- The selected jets are consecutive strong derivatives. The Taylor
comparison at t uses only the lower cutoff t/2 and no time mesh. -/
theorem selected_derivative (w : ∀ n, MixedPath (L n) x) (j : ℕ) (ht : 0 < t) :
    HasDerivAt (selected w j) (selected w (j+1) t) t := by
  let c := Flow.pointCap (j+2) (meshCost r A B.b) (‖x‖^2)
  refine derivative_limit (g := selected w (j+1)) (M := c/(t/2)^(j+2)) ht
    (sample_derivative w j) (sample_derivative w (j+1)) ?_
    (fun s hs => (select_jet a b p m w j hs).1) (select_jet a b p m w (j+1) ht).1
  intro n s hs
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hu : 0 < s := (half_pos ht).trans_le hs
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos ht).le hs _) (norm_nonneg _)).trans
    ((w n).all_orders a b (m n) (j+2) s hu).1

end GalerkinLimit

end CNSAV.Domain
