import CNSAV.PotentialComponents

/-! Instantiation of the scalar Kato–Ponce theorem on the concrete plane velocity space. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable (a : SmoothPotential r C) (go : GrafakosOh r C) (hc : 0 ≤ C)
include a go hc

/-- Apply the scalar rule to a chosen pair of compactly supported
coordinates, and control the scalar inputs by the vector measurements. -/
theorem component_rule (hi : GOIndices r 0 1 r (1-r))
    (hx : x ∈ planeSmooth) (hy : y ∈ planeSmooth) (j i : Fin 2) :
    scalarLp 1 (fun t => vectorLift r (componentMul j x y) t i) ≤
      C*(planeLp 0 x*(potentials r).potential 1 y+
        (potentials r).potential r x*planeLp (1-r) y) := by
  have he := componentMul_ae (smooth_memLp hx ⊤) y j
  have h₁ := (a.middle x hx).1
  have h₂ : MemLp (vectorLift r y) (index 1) volume := by
    rw [index_one]
    exact (a.equivalence _ hy).1
  obtain ⟨f,hf,hk,hx'⟩ := hx
  obtain ⟨g,hg,hl,hy'⟩ := hy
  have h : componentMul j x y =ᵐ[volume] (fun t => f t j • g t) := by
    refine he.trans ?_
    filter_upwards [hx',hy'] with t ht he
    rw [ht,he]
  rw [lift_component r h]
  let F := testCoordinate hf hk j
  let G := testCoordinate hg hl i
  apply (go hi F G).trans
  apply mul_le_mul_of_nonneg_left _ hc
  apply add_le_add
  · exact mul_le_mul (testCoordinate_le hf hk hx' 0 j)
      (scalarLift_le hy' h₂ i) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact mul_le_mul (scalarLift_le hx' h₁ j)
      (testCoordinate_le hg hl hy' (1-r) i) ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- The two coordinates cost at most twice the scalar constant. -/
theorem smooth_rule (hk : 2*C ≤ A) : SmoothLeibniz (potentials r) planeSmooth r A := by
  intro hi x hx y hy j
  have h := vector_mass_le (a.equivalence _ (smooth_componentMul hx hy j)).1
  change (eLpNorm _ (index 1) volume).toReal ≤ _
  rw [index_one]
  apply (h.trans (add_le_add (component_rule a go hc hi hx hy j 0)
    (component_rule a go hc hi hx hy j 1))).trans
  rw [← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hk (add_nonneg
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))

end CNSAV.Domain
