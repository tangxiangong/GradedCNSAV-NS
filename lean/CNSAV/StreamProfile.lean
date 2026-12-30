import CNSAV.WeakLoad
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Plane stream functions for the first-step obstruction.
The classical solenoidal condition is transferred to weak normal
flux on the physical polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {c d : Plane} {r s : ℝ}

/-- Clockwise rotation of a scalar gradient. -/
noncomputable def clockwise (φ : Plane → ℝ) (x : Plane) : Plane :=
  !₂[fderiv ℝ φ x (axis 1),-fderiv ℝ φ x (axis 0)]

/-- The two-dimensional pointwise divergence equation. -/
def Solenoidal (v : Plane → Plane) :=
  ∀ x, fderiv ℝ v x (axis 0) 0+fderiv ℝ v x (axis 1) 1=0

/-- Closed support of a rotated gradient. -/
theorem clockwise_support (φ : Plane → ℝ) : tsupport (clockwise φ) ⊆ tsupport φ := by
  apply (support_under (f := fderiv ℝ φ) ?_).trans (tsupport_fderiv_subset ℝ)
  intro x hx
  ext i
  fin_cases i <;> simp [clockwise,hx]

/-- Smoothness of the field made from a stream function. -/
theorem clockwise_smooth (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (clockwise φ) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun x => fderiv ℝ φ x (axis i)) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  apply (contDiff_piLp _).mpr
  intro i
  fin_cases i
  · exact h 1
  · exact (h 0).neg

/-- Differentiating in the two coordinate directions commutes
for the chosen smooth stream functions. -/
theorem mixed_symmetric (hφ : ContDiff ℝ ∞ φ) (x y z : Plane) :
    fderiv ℝ (fun a => fderiv ℝ φ a y) x z =
      fderiv ℝ (fun a => fderiv ℝ φ a z) x y := by
  have hh := (hφ.fderiv_right (by simp) (m := ∞)).differentiable (by simp) x
  have he := hφ.contDiffAt (x := x) |>.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  simp [fderiv_clm_apply hh (differentiableAt_const _)]
  exact he z y

/-- Pointwise divergence vanishes by equality of mixed derivatives. -/
theorem clockwise_solenoidal (hφ : ContDiff ℝ ∞ φ) : Solenoidal (clockwise φ) := by
  intro x
  have h := clockwise_smooth hφ
  rw [← component_derivative h,← component_derivative h]
  change fderiv ℝ (fun a => fderiv ℝ φ a (axis 1)) x (axis 0)+
    fderiv ℝ (fun a => -fderiv ℝ φ a (axis 0)) x (axis 1)=0
  rw [fderiv_fun_neg,ContinuousLinearMap.neg_apply,mixed_symmetric hφ,add_neg_cancel]

/-- On a compact test the weak divergence is the actual classical
divergence, so no trace theorem on the disk boundaries is needed. -/
theorem Test.div_zero (hf : Test Ω f) (h : Solenoidal f) :
    divergence Ω hf.mass=0 := by
  rw [divergence,LinearMap.comp_apply,trace,LinearMap.add_apply,hf.grad]
  apply rep_ext
  apply ae_restrict_of_ae
  refine (rep_add _ _).trans (EventuallyEq.trans ?_ rep_zero.symm)
  filter_upwards [hf.jacobian.coord (0,0),hf.jacobian.coord (1,1)] with x hx hy
  rw [Pi.add_apply,hx,hy]
  exact h x

/-- Full continuous constraint for compact, solenoidal profiles. -/
theorem Test.free (hf : Test Ω f) (hd : TraceDensity Ω) (h : Solenoidal f) :
    hf.mass ∈ Domain.free Ω := dir_free hd hf.dir (hf.div_zero h)

/-- A smooth solenoidal field supported strictly inside a unit disk. -/
structure Profile (v : Plane → Plane) : Prop where
  /-- Classical regularity. -/
  smooth : ContDiff ℝ ∞ v
  /-- A full zero collar is available outside the closed support. -/
  inside : tsupport v ⊆ ball 0 1
  /-- Local solenoidality. -/
  solenoidal : Solenoidal v

/-- From a compactly supported stream function to a plane profile. -/
theorem profile_of_stream (h : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ ball 0 1) :
    Profile (clockwise φ) :=
  ⟨clockwise_smooth h,(clockwise_support φ).trans hs,clockwise_solenoidal h⟩

/-- The self-advection pairing before any spatial rescaling. -/
noncomputable def profilePair (f k : Plane → Plane) :=
  ∫ x, ⟪multiply (f x) (jacobian f x),k x⟫

end CNSAV.Domain
