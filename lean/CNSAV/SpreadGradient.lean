import CNSAV.WholeGradient
import CNSAV.PartialCongruence

/-! Zero extension on H¹₀ and restriction on H¹ by testing the actual fields. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {ι : Type*} [Fintype ι]

private theorem spread_component (v : Mass Ω (EuclideanSpace ℝ ι)) (i : ι) :
    rep (coord Ω i v) =ᵐ[volume] (fun t => spread Ω (EuclideanSpace ℝ ι) v t i) :=
  (coord_rep v i).trans ((spread_ae v).symm.mono (fun _ h =>
    congrArg (fun z : EuclideanSpace ℝ ι => z i) h))

/-- There is no distributional boundary term in the first derivatives
of a no-slip field extended by zero. -/
theorem spread_gradient (hu : u ∈ dir Ω) :
    WholeGrad (spread Ω Plane u) (spread Ω Tensor (grad Ω u)) :=
  fun i j => Partial.congr (grad_zero_extension hu i j)
    (spread_component _ i) (spread_component _ (i,j))

/-- The whole-plane H¹ size is exactly the original no-slip size. -/
theorem spread_first (hu : u ∈ dir Ω) :
    spread Ω Plane u ∈ wholeFirst.space ∧ wholeFirst.size (spread Ω Plane u)=firstNorm u := by
  refine ⟨⟨_,spread_gradient hu⟩,?_⟩
  change ‖spread Ω Plane u‖+‖whole_graph.map (spread Ω Plane u)‖=_
  rw [whole_graph.eval (spread_gradient hu),LinearIsometry.norm_map,LinearIsometry.norm_map]
  rfl

/-- The jth partial derivative is the zero extension of the jth
interior column. No trace condition on the column is required. -/
theorem spread_partial (hu : u ∈ dir Ω) (j : Fin 2) :
    wholePartial j (spread Ω Plane u)=spread Ω Plane (derivative Ω j u) := by
  change (columnMap j).compLp (whole_graph.map (spread Ω Plane u))=_
  rw [whole_graph.eval (spread_gradient hu)]
  apply Lp.ext
  refine EventuallyEq.trans ?_ ((spread_ae _).trans (rep_comp (columnMap j) (grad Ω u))).symm
  filter_upwards [(columnMap j).coeFn_compLp (spread Ω Tensor (grad Ω u)),
    spread_ae (grad Ω u)] with t ht he
  rw [ht,he]

/-- A whole-plane component agrees with the scalar representative
of the corresponding component after restriction to the polygon. -/
theorem restrict_component (Ω : Polygon) (w : Whole (EuclideanSpace ℝ ι)) (i : ι) :
    (fun t => w t i) =ᵐ[area Ω] rep (coord Ω i (localize Ω (EuclideanSpace ℝ ι) w)) := by
  have h := (rep_ae _).trans (localize_ae Ω w)
  refine EventuallyEq.trans ?_ (ae_restrict_of_ae (coord_rep _ i).symm)
  exact h.symm.mono (fun _ he => congrArg (fun z : EuclideanSpace ℝ ι => z i) he)

/-- Restriction of a plane field keeps its interior weak gradient. -/
theorem localize_gradient (Ω : Polygon) (hx : x ∈ wholeFirst.space) :
    Grad false (localize Ω Plane x) (localize Ω Tensor (wholeGradient x)) :=
  fun i j => (whole_graph.spec hx i j).localize Ω.isOpen (subset_univ _)
    (restrict_component Ω _ i) (restrict_component Ω _ (i,j))

/-- Restriction decreases the intrinsic H¹ norm. -/
theorem localize_first (Ω : Polygon) (hx : x ∈ wholeFirst.space) :
    localize Ω Plane x ∈ first Ω ∧ firstNorm (localize Ω Plane x) ≤ wholeFirst.size x := by
  have h := localize_gradient Ω hx
  refine ⟨⟨_,h⟩,?_⟩
  rw [firstNorm,grad,(vectorGradient Ω false).eval h]
  exact add_le_add (localize_le _ _) (localize_le _ _)

end CNSAV.Domain
