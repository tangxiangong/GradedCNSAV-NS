import CNSAV.PlaneMultiplication
import CNSAV.HomogeneousScaling
import CNSAV.Bessel
import Mathlib.Analysis.Distribution.SchwartzSpace

/-! The real part of the inhomogeneous Fourier multiplier in the convention of Grafakos and Oh (2014). -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}

/-- Inverse transform of the symbol times the forward transform of a
real input. The inner integral is taken first. We use this formula
only on representatives agreeing a.e. with compact smooth functions. -/
noncomputable def scalarLift (r : ℝ) (φ : Plane → ℝ) (z : Plane) : ℝ :=
  ∫ ξ : Plane, (1+‖ξ‖^2)^(r/2) * ∫ t : Plane, Real.cos (2*Real.pi*⟪z-t,ξ⟫)*φ t

/-- The potential applied to each velocity component. -/
noncomputable def vectorLift (r : ℝ) (x : Whole Plane) (z : Plane) : Plane :=
  WithLp.toLp 2 (fun j => scalarLift r (fun t => x t j) z)

/-- Changing a representative on a null set does not change any
component of its Fourier potential. -/
theorem lift_component (r : ℝ) (he : x =ᵐ[volume] f) (j : Fin 2) :
    (fun z => vectorLift r x z j)=scalarLift r (fun t => f t j) := by
  funext z
  change scalarLift _ _ _=_
  unfold scalarLift
  apply integral_congr_ae
  filter_upwards with ξ
  apply congrArg (fun a => (1+‖ξ‖^2)^(r/2)*a)
  apply integral_congr_ae
  filter_upwards [he] with t ht
  rw [ht]

/-- All whole-plane quantities in the smooth-product and dilation
arguments are evaluated on the concrete mass space. -/
noncomputable def potentials (r : ℝ) : Bessel (Whole Plane) where
  lp := planeLp
  potential t x := (eLpNorm (vectorLift r x) (index t) volume).toReal
  mul := componentMul
  partialMap := wholePartial
  homogeneous := homogeneous r
  rescale s := scaleAt 0 s Plane
  nonneg _ _ := ENNReal.toReal_nonneg
  pos _ _ := ENNReal.toReal_nonneg

/-- Scalar Lebesgue norm with the doubled reciprocal index. -/
noncomputable def scalarLp (t : ℝ) (φ : Plane → ℝ) :=
  (eLpNorm φ (index t) volume).toReal

/-- Grafakos and Oh (2014), Theorem 1, inhomogeneous estimate
(arXiv:1303.5144v1 (2), author manuscript (3)), on the plane with
target L². The two Hölder pairs are encoded in GOIndices. -/
def GrafakosOh (r C : ℝ) :=
  GOIndices r 0 1 r (1-r) → ∀ f g : SchwartzMap Plane ℝ,
    scalarLp 1 (scalarLift r (fun t => f t*g t)) ≤
      C*(scalarLp 0 f*scalarLp 1 (scalarLift r g)+scalarLp r (scalarLift r f)*scalarLp (1-r) g)

/-- Ordinary Sobolev embedding for the smooth potential, and
the L² Bessel characterization of the intrinsic fractional norm.
These contain no product, divergence or discrete projection. -/
structure SmoothPotential (r C : ℝ) : Prop where
  /-- The positive fractional order acts from H¹ into L^(2/r). -/
  middle : ∀ x ∈ planeSmooth, MemLp (vectorLift r x) (index r) volume ∧
    (potentials r).potential r x ≤ C*wholeFirst.size x
  /-- Bessel characterization in L², in both directions. -/
  equivalence : ∀ x ∈ planeSmooth, MemLp (vectorLift r x) 2 volume ∧
    (wholeLow r).size x ≤ C*(potentials r).potential 1 x ∧
    (potentials r).potential 1 x ≤ C*(wholeLow r).size x

/-- Embed a coordinate of a compactly supported smooth representative
into the Schwartz class required by the scalar product theorem. -/
noncomputable def testCoordinate (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (j : Fin 2) : SchwartzMap Plane ℝ :=
  (show HasCompactSupport (fun t => f t j) from IsCompact.of_isClosed_subset hc
    (isClosed_tsupport _) (support_under (by intro z hz; simp [hz]))).toSchwartzMap
      ((contDiff_piLp _).mp hf j)

end CNSAV.Domain
