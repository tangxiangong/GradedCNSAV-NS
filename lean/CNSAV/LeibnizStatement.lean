import CNSAV.LiftVariation
import CNSAV.WholeTensorFactors

/-! The two-dimensional inhomogeneous fractional product statement, with weak derivatives and the entire matrix norm on the right. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
open Potential
variable {B : Radii Ω}

/-- The physical Cartesian contraction on zero extensions in the
full plane. Each factor multiplies an actual weak partial derivative. -/
noncomputable def planeAdvection (x y : Whole Plane) :=
  componentMul 0 x (wholePartial 0 y)+componentMul 1 x (wholePartial 1 y)

/-- Whole-plane conclusions used between zero extension and
restriction of the advective product to the polygon. -/
structure WholeProducts (r A : ℝ) : Prop where
  /-- Unique extension of the stated real Fourier multiplier. -/
  operator : ∀ x ∈ (wholeLow r).space, ∃! z, Lifts r x z
  /-- Equivalence of Bessel and intrinsic norms on the entire class. -/
  equivalent : ∀ x z, Lifts r x z → (wholeLow r).size x ≤ A*‖z‖ ∧ ‖z‖ ≤ A*(wholeLow r).size x
  /-- Strong critical exponent for the positive-order multiplier. -/
  first : ∀ x ∈ wholeFirst.space, ∀ z, Lifts r x z →
    MemLp z (index r) volume ∧ planeLp r z ≤ A*wholeFirst.size x
  /-- Strong critical exponent for the entire gradient tensor. -/
  second : ∀ y ∈ (wholeHigh r).space, MemLp (wholeGradient y) (index (1-r)) volume ∧
    planeGradLp r y ≤ 2*A*planeGradLow r y
  /-- Exact form of the Leibniz estimate before either finite
  exponent is replaced by its Sobolev bound. -/
  leibniz : ∀ x ∈ (wholeHigh r).space, ∀ z, Lifts r x z →
    ∀ y ∈ (wholeHigh r).space, planeAdvection x y ∈ (wholeLow r).space ∧
      (wholeLow r).size (planeAdvection x y) ≤
        2*A^3*(planeLp 0 x*planeGradLow r y+planeLp r z*planeGradLp r y)

end CNSAV.Domain
