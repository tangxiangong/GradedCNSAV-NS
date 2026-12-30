import CNSAV.ScaledDifferences
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! The fixed-triangle input for the broken estimate. All the scaling
factors, including the one for the pulled gradient, are derived
separately from that input. -/

namespace CNSAV.FEM
open Set MeasureTheory
open scoped BigOperators

variable {Y : Type*} [NormedAddCommGroup Y] {r h A : ℝ} {n : ℕ}
variable {T : Triangle} {u : Plane → Y}
variable [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {g : Plane → Plane →L[ℝ] Y}
open scoped ContDiff

/-- A classical scalar test on an open subset of the plane. -/
def TestOn (O : Set Plane) (φ : Plane → ℝ) :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O

/-- Weak derivative on an open set, tested in every direction. -/
def WeakDerivative (O : Set Plane) (u : Plane → Y) (g : Plane → Plane →L[ℝ] Y) :=
  ∀ φ, TestOn O φ → ∀ v, (∫ x in O, φ x • g x v)=
    -(∫ x in O, (fderiv ℝ φ x v) • u x)

/-- First order data on an open cell, represented by zero outside it.
The derivative is taken only inside the cell. -/
structure LocalH1 (O : Set Plane) (u : Plane → Y) (g : Plane → Plane →L[ℝ] Y) : Prop where
  /-- Representative of the field. -/
  measurable : Measurable u
  /-- Support convention for the zero extension. -/
  field : ∀ x ∉ O, u x=0
  /-- Support convention for the interior gradient. -/
  gradient : ∀ x ∉ O, g x=0
  /-- Field mass. -/
  mass : Integrable (fun x => ‖u x‖^2)
  /-- Measurable gradient. -/
  derivative : AEStronglyMeasurable g volume
  /-- Gradient mass. -/
  energy : Integrable (fun x => ‖g x‖^2)
  /-- Distributional identity on the cell. -/
  weak : WeakDerivative O u g

/-- Fixed-domain input from H¹ to H^r followed by subcritical zero
extension, McLean (2000), Lemma 3.32 and Theorem 3.33. The squared
norm constant A is independent of all physical triangles. -/
def ReferenceExtension (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] (r A : ℝ) :=
  r ∈ Ioo (0:ℝ) (1/2) → ∀ u : Plane → Y, ∀ g : Plane → Plane →L[ℝ] Y,
    LocalH1 (interior reference) u g → Integrable (differences r u) ∧
    seminormSq r u ≤ A*(massSq u+massSq g)

/-- Interior gradient of the pullback under an affine change of variables. -/
noncomputable def pullGradient (T : Triangle) (g : Plane → Plane →L[ℝ] Y) (x : Plane) :=
  (g (T.map x)).comp T.frame.toContinuousLinearMap

/-- Local weak H¹ data written in physical and reference coordinates. -/
structure Piece (T : Triangle) (u : Plane → Y) (g : Plane → Plane →L[ℝ] Y) : Prop where
  /-- Physical cell data. -/
  physical : LocalH1 (interior T.cell) u g
  /-- The same field in reference coordinates. -/
  pulled : LocalH1 (interior reference) (u ∘ T.map) (pullGradient T g)

/-- The upper singular value controls the operator norm of the frame. -/
theorem Triangle.Shape.frame_bound (s : T.Shape h A) :
    ‖T.frame.toContinuousLinearMap‖ ≤ A*h := by
  have ht := s.pos
  have ha := s.one
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  simpa [Triangle.map] using s.upper x 0

omit [BorelSpace Y] [SecondCountableTopology Y] in
/-- Scaling of the local first derivative, including the area factor. -/
theorem Piece.derivative (b : Piece T u g) (s : T.Shape h A) :
    T.jac*massSq (pullGradient T g) ≤ (A*h)^2*massSq g := by
  have hi := (T.integrable b.physical.energy).const_mul ((A*h)^2)
  have h₁ : ∀ x, ‖pullGradient T g x‖^2 ≤ (A*h)^2*‖g (T.map x)‖^2 := by
    intro x
    rw [← mul_pow,mul_comm]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left s.frame_bound (norm_nonneg _))) 2
  have h := integral_mono b.pulled.energy hi h₁
  rw [integral_const_mul] at h
  rw [T.mass g,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h T.jac_pos.le

end CNSAV.FEM
