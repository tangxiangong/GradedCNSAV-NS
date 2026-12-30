import CNSAV.KernelCalculus

/-! Divergence-free smoothing by reflected tests without a discrete projection. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l : Plane → ℝ} {X Y : Whole E}
variable (a : Kernel k)
include a

/-- An identically zero weak divergence kills the classical divergence
of the convolution at every point. -/
theorem Kernel.divergence (hx : x ∈ planeFree) (t : Plane) :
    divPoint (convolve k x) t=0 := by
  have h := plane_free_iff.mp hx _ (a.reflection t)
  have hi (j : Fin 2) : Integrable (fun p => fderiv ℝ k (t-p) (axis j)*x p j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp
      ((a.along (axis j)).integrable_swap x t)
  rw [divPoint,a.derivative,a.derivative,(a.along _).component,(a.along _).component,
    ← integral_add (hi 0) (hi 1)]
  refine Eq.trans ?_ ((congrArg Neg.neg h).trans neg_zero)
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with p
  simp only [PiLp.inner_apply,Fin.sum_univ_two,nabla_apply,a.reflection_derivative,
    RCLike.inner_apply,conj_trivial]
  ring

/-- The smoothed mass field is distributionally solenoidal. -/
theorem Kernel.free (hx : x ∈ planeFree) : a.mass x ∈ planeFree := by
  apply plane_free_iff.mpr
  intro φ hφ
  have h := smooth_divergence (a.smoothing x) φ hφ
  simp only [a.divergence hx,mul_zero,integral_zero,zero_eq_neg] at h
  refine Eq.trans ?_ h
  exact integral_congr_ae ((a.mass_ae x).mono fun z he => congrArg (fun v => ⟪nabla φ z,v⟫) he)

end CNSAV.Domain
