import CNSAV.SupportBody

/-! An exterior normalization constant for a primitive whose differential vanishes off a bounded convex body. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {L : Plane → Plane →L[ℝ] ℝ} {x y z : Plane} {s t : ℝ}
variable {K U : Set Plane}

/-- A differentiable scalar whose derivative vanishes outside K
has the same value at any two points of a convex set disjoint from K. -/
theorem exterior_eq (h : Differentiable ℝ φ) (hz : ∀ x ∉ K, fderiv ℝ φ x=0)
    (hs : Convex ℝ U) (hd : Disjoint U K) (hx : x ∈ U) (hy : y ∈ U) : φ x=φ y := by
  have hh := hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (C := 0)
    (fun z _ => h z) (fun z hu => by
      rw [hz z (fun hk => disjoint_left.mp hd hu hk),norm_zero]) hy hx
  rw [zero_mul] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)

/-- In the plane the primitive takes a single value on the complement.
The two vertical sides are connected through the same horizontal side. -/
theorem exterior_value (hc : IsClosed K) (hk : Convex ℝ K) (hb : Bornology.IsBounded K)
    (h : Differentiable ℝ φ) (hz : ∀ x ∉ K, fderiv ℝ φ x=0) :
    ∃ c : ℝ, ∀ x ∉ K, φ x=c := by
  obtain ⟨R,_,hR⟩ := hb.subset_ball_lt 0 0
  have hh (i : Fin 2) {x : Plane} (hx : x ∈ K) : |x i| < R := by
    change ‖x i‖ < R
    apply (PiLp.norm_apply_le x i).trans_lt
    simpa using hR hx
  have hp (i : Fin 2) {x y : Plane} (hx : R ≤ x i) (hy : R ≤ y i) : φ x=φ y :=
    exterior_eq h hz (convex_halfSpace_ge
      (EuclideanSpace.proj (𝕜 := ℝ) i).isLinear R)
      (disjoint_left.mpr (fun _ hu hv => ((abs_lt.mp (hh i hv)).2.not_ge hu))) hx hy
  have hn {x y : Plane} (hx : x 0 ≤ -R) (hy : y 0 ≤ -R) : φ x=φ y :=
    exterior_eq h hz (convex_halfSpace_le
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).isLinear (-R))
      (disjoint_left.mpr (fun _ hu hv => ((abs_lt.mp (hh 0 hv)).1.not_ge hu))) hx hy
  let y₁ : Plane := !₂[R,R]
  let y₂ : Plane := !₂[-R,R]
  refine ⟨φ y₁,?_⟩
  intro x hx
  obtain ⟨U,hu,hd,hx',y,hy,hs⟩ := exterior_side hc hk hx R
  rw [exterior_eq h hz hu hd hx' hy]
  rcases hs with hs|hs
  · exact hp 0 hs le_rfl
  · exact (hn (y := y₂) hs le_rfl).trans (hp 1 le_rfl le_rfl)

end CNSAV.Domain
