import CNSAV.PlaneMultiplication
import CNSAV.FractionalColumns

/-! Reconstruction of the physical convection term after zero extension and two coordinate products. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}

/-- The zero extension of a bounded field is bounded on the plane. -/
theorem spread_bounded (hu : u ∈ bounded Ω) : MemLp (spread Ω Plane u) ⊤ volume :=
  ⟨Lp.aestronglyMeasurable _,by rw [spread_norm]; exact (sup_mem hu).2⟩

/-- Each restricted Cartesian product uses the actual coefficient
and interior derivative on the polygon. -/
theorem local_component (hu : u ∈ bounded Ω) (hv : v ∈ dir Ω) (j : Fin 2) :
    componentMul j (spread Ω Plane u) (wholePartial j (spread Ω Plane v)) =ᵐ[area Ω]
      (fun t => u t j • columnMap j (grad Ω v t)) := by
  rw [spread_partial hv]
  refine EventuallyEq.trans (ae_restrict_of_ae (s := Ω.region) (componentMul_ae (spread_bounded hu)
    (spread Ω Plane (derivative Ω j v)) j)) ?_
  have h (w : Velocity Ω) : spread Ω Plane w =ᵐ[area Ω] w :=
    EventuallyEq.trans (ae_restrict_of_ae (spread_ae w)) (rep_ae w)
  have he : derivative Ω j v =ᵐ[area Ω] (fun t => columnMap j (grad Ω v t)) :=
    (columnMap j).coeFn_compLp (grad Ω v)
  filter_upwards [h u,(h (derivative Ω j v)).trans he] with t ht ht'
  rw [ht,ht']

/-- Summing the coordinate products and restricting gives exactly
the advective term in the weak equation. -/
theorem local_contraction (hu : u ∈ bounded Ω) (hv : v ∈ dir Ω) :
    localize Ω Plane (componentMul 0 (spread Ω Plane u) (wholePartial 0 (spread Ω Plane v))+
      componentMul 1 (spread Ω Plane u) (wholePartial 1 (spread Ω Plane v)))=advect Ω u v := by
  apply Lp.ext
  refine (localize_ae Ω _).trans (EventuallyEq.trans (ae_restrict_of_ae
    (Lp.coeFn_add _ _)) (EventuallyEq.trans ?_ (advect_ae hu v).symm))
  filter_upwards [local_component hu hv 0,local_component hu hv 1] with t h₀ h₁
  rw [Pi.add_apply,h₀,h₁]
  rfl

end CNSAV.Domain
