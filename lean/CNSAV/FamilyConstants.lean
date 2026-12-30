import CNSAV.PhysicalHarmonic
import CNSAV.LargerConstants
import CNSAV.InteriorDensity

/-! Analytical constants fixed before the triangulation, the initial datum and the temporal grid. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {e : Element} {hs : strong Ω ≤ bounded Ω} {d : Representation (forms hs)}
    {p : Scalar Ω}
variable {β r : ℝ} {S : Sobolev (Velocity Ω)} {D K : Velocity Ω →L[ℝ] Velocity Ω}
variable {B : Radii Ω} {M : ℝ}

/-- Numerical requirements on one common upper bound A. The shape
constant κ, the inf-sup lower bound β, the fixed-domain coefficient C
and the reference polynomial coefficient M have different origins. -/
structure FamilyBounds (B : Radii Ω) (κ β C M A : ℝ) : Prop where
  /-- Ordinary inequalities remain valid. -/
  lower : C ≤ A
  /-- Transfer of reference polynomial bounds. -/
  inverse : 2*κ*M ≤ A
  /-- Vertex differences for the gradient of an interpolated test. -/
  nodal : 4*κ^2 ≤ A
  /-- Normalization of an inf-sup witness. -/
  pressure : 2 ≤ A*β
  /-- Coarsest possible mesh. -/
  diameter : Metric.diam Ω.region ≤ A
  /-- Mean-zero bound, obtained by averaging along the two half-segments. -/
  mean : 1+2*Metric.diam Ω.region ≤ A
  /-- Order-shifted interpolation. -/
  higher : C*(1+C) ≤ A
  /-- Broken field criterion. -/
  broken : 2*(1+C)^2 ≤ A
  /-- Whole-space norm equivalence and product constants. -/
  plane : planeCost C ≤ A
  /-- Derivative on the mollifier. -/
  kernel : 1+derivativeWeight density/B.a ≤ A
  /-- Difference under mollification. -/
  radius : B.a ≤ A

/-- Existence with the required quantifier order. The bound has
no dependence on a finite-dimensional space, a diameter h or a
number of temporal intervals. -/
theorem family_bounds (B : Radii Ω) (κ C M : ℝ) (hb : 0 < β) :
    ∃ A, FamilyBounds B κ β C M A := by
  apply Eventually.exists (f := (atTop : Filter ℝ))
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop (2*κ*M),
    eventually_ge_atTop (4*κ^2),eventually_ge_atTop (2/β),
    eventually_ge_atTop (Metric.diam Ω.region),eventually_ge_atTop (1+2*Metric.diam Ω.region),
    eventually_ge_atTop (C*(1+C)),
    eventually_ge_atTop (2*(1+C)^2),eventually_ge_atTop (planeCost C),
    eventually_ge_atTop (1+derivativeWeight density/B.a),eventually_ge_atTop B.a]
    with A h₀ h₁ h₂ h₃ h₄ hm h₅ h₆ h₇ h₈ h₉
  exact ⟨h₀,h₁,h₂,(div_le_iff₀ hb).mp h₃,h₄,hm,h₅,h₆,h₇,h₈,h₉⟩

/-- The velocity Gagliardo–Nirenberg inequality is monotone in its constant. -/
theorem Gagliardo.enlarge (a : Gagliardo Ω r C) (ha : C ≤ A) : Gagliardo Ω r A :=
  fun _ hu => ⟨(a _ hu).1,(a _ hu).2.trans (by gcongr)⟩

/-- Enlarge both velocity and normalized pressure bounds in the
continuous mixed Stokes problem without changing the solution. -/
theorem StokesRegularity.enlarge (a : StokesRegularity Ω C) (ha : C ≤ A) :
    StokesRegularity Ω A := by
  intro x
  obtain ⟨z,hz,p,hp,hf,ht,he⟩ := a x
  exact ⟨z,hz,p,hp,hf,ht,he.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))⟩

/-- The same weak Poisson solution works with an enlarged constant. -/
theorem DirichletPoisson.enlarge (a : DirichletPoisson Ω C) (ha : C ≤ A) :
    DirichletPoisson Ω A := by
  intro x
  obtain ⟨p,hp,ht,he⟩ := a x
  exact ⟨p,hp,ht,he.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))⟩

end CNSAV.Domain
