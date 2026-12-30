import CNSAV.RegularHigh
import CNSAV.KernelAction

/-! The scaled probability kernel gives a compact smooth approximation of each compactly supported plane mass field. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
open Metric
open scoped Pointwise
variable {s : ℝ}

/-- The support of a regularization is contained in the sum of the
original compact carrier and the closed ball of the smoothing radius. -/
theorem regularize_compact (hs : 0 < s) (hx : IsCompact (carrier x)) :
    regularize Plane s x ∈ planeSmooth := by
  let a := scaled_density hs
  rw [regularize_eq hs]
  have ha : carrier (a.mass x) ⊆ carrier x+closedBall (0:Plane) s := by
    intro z hz
    obtain ⟨y,hy,w,hw,he⟩ := a.support_sum x hs.le a.radius hz
    exact ⟨y,hy,w,by simpa using hw,he⟩
  have hf := a.smoothing x
  have he := a.mass_ae x
  exact ⟨_,hf,(hx.add (isCompact_closedBall _ _)).of_isClosed_subset
    (isClosed_tsupport _) ((support_subset_carrier hf.continuous he).trans ha),he⟩

/-- Zero extension from the bounded polygon has compact carrier
even when it has a nonzero trace. -/
theorem compact_spread (u : Velocity Ω) : IsCompact (carrier (spread Ω Plane u)) :=
  Ω.bounded.isCompact_closure.of_isClosed_subset (closed_carrier _) (carrier_spread u)

end CNSAV.Domain
