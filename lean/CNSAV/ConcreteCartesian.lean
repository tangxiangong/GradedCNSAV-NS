import CNSAV.CartesianAction
import CNSAV.ConcreteDilation
import CNSAV.FourierPotential
import CNSAV.ZeroGradient

/-! Realizing the Cartesian derivative, extension and product identities on each polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- The physical fields, their zero extensions and their restrictions
satisfy every Cartesian rule used in the product estimate. -/
theorem cartesian (B : Radii Ω) (hs : strong Ω ≤ bounded Ω) (ha : 1 ≤ A)
    (a : OrdinaryInterpolation Ω r C) (hr : 0 < r) :
    Cartesian (planeMaps B) (fields hs) (sobolev Ω r) (potentials r) (derivative Ω)
      (wholeLow r) (wholeHigh r) r A := by
  refine ⟨fun z => (spread Ω Plane).norm_map z,?_,fun _ => spread_first,
    fun _ h => spread_partial h,?_,fun z _ => high_mass _ z,?_,?_,?_,
    fun _ hu _ hv => local_contraction hu hv⟩
  · intro z _
    change planeLp 0 (spread Ω Plane z)=normAt 0 z
    rw [planeLp,normAt,spread_norm]
  · intro z hz
    obtain ⟨hm,he⟩ := localize_fractional Ω (r := r) (w := z) hz
    exact ⟨hm,he.trans (le_mul_of_one_le_left ((wholeLow r).nonneg _) ha)⟩
  · intro z hz j
    obtain ⟨hm,he⟩ := fractional_derivative hz j
    exact ⟨hm,he.trans (le_mul_of_one_le_left ((sobolev Ω r).high.nonneg _) ha)⟩
  · intro z _ h
    exact (columns_finite a hr h).2
  · intro x hx h
    obtain ⟨hm,he⟩ := whole_characterization (x := x) (r := r) hx h
    exact ⟨hm,he.trans (le_mul_of_one_le_left (((wholeHigh r).nonneg x).trans he) ha)⟩

end CNSAV.Domain
