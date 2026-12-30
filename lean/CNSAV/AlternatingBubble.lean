import CNSAV.MomentArithmetic
import CNSAV.CubicStream
import CNSAV.PolynomialDegree

/-! The signed barycentric bubble and its Cartesian gradient on the reference triangle. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

/-- First barycentric coordinate, complementing the two Cartesian ones. -/
noncomputable def lambda (x : Plane) := 1-x 0-x 1

/-- Alternating bubble with the vertex ordering used for the fixed datum. -/
noncomputable def alternating (x : Plane) :=
  lambda x*x 0*x 1*(lambda x-x 0)*(x 0-x 1)*(x 1-lambda x)

/-- The stream has total degree at most six. -/
theorem alternating_poly : FEM.Polynomial 6 alternating := by
  have x := FEM.Polynomial.coordinate 0
  have y := FEM.Polynomial.coordinate 1
  have z : FEM.Polynomial 1 lambda :=
    (((FEM.Polynomial.constant 1).mono (by decide : 0 ≤ 1)).sub x).sub y
  exact ((((z.mul x).mul y).mul (z.sub x)).mul (x.sub y)).mul (y.sub z)

/-- Sparse integer expansion of the stream. -/
def bubbleTerms : List Term :=
  [(2,5,1),(5,4,2),(-5,4,1),(-6,3,2),(4,3,1),(-5,2,4),
   (6,2,3),(-1,2,1),(-2,1,5),(5,1,4),(-4,1,3),(1,1,2)]

/-- Expansion of the first component of the gradient. -/
def dxTerms : List Term :=
  [(10,4,1),(20,3,2),(-20,3,1),(-18,2,2),(12,2,1),(-10,1,4),
   (12,1,3),(-2,1,1),(-2,0,5),(5,0,4),(-4,0,3),(1,0,2)]

/-- Expansion of the second component of the gradient. -/
def dyTerms : List Term :=
  [(2,5,0),(10,4,1),(-5,4,0),(-12,3,1),(4,3,0),(-20,2,3),
   (18,2,2),(-1,2,0),(-10,1,4),(20,1,3),(-12,1,2),(2,1,1)]

/-- The sparse expansion represents the actual factored polynomial. -/
theorem bubble_expansion (x : Plane) : alternating x=evaluate bubbleTerms x := by
  simp [alternating,lambda,evaluate,bubbleTerms,monomial]
  ring

set_option maxHeartbeats 800000 in
/-- The two arrays are certified by differentiating the original
factored bubble on the whole plane. -/
theorem bubble_gradient (x : Plane) :
    fderiv ℝ alternating x (axis 0)=evaluate dxTerms x ∧
    fderiv ℝ alternating x (axis 1)=evaluate dyTerms x := by
  have a := coord_diff 0 x
  have b := coord_diff 1 x
  have c := (a.const_sub 1).fun_sub b
  have h := (((((c.fun_mul a).fun_mul b).fun_mul (c.fun_sub a)).fun_mul
    (a.fun_sub b)).fun_mul (b.fun_sub c)).fderiv
  unfold alternating lambda
  rw [h]
  constructor <;> simp [axis,EuclideanSpace.single_apply,dxTerms,dyTerms,evaluate,monomial] <;> ring

end CNSAV.Experiment
