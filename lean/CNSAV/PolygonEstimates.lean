import CNSAV.NavierStokes
import CNSAV.RTVelocity

/-! Continuum estimates in physical norms. Hölder and the
first-order interpolation bound are consequences of the integral
pairings, rather than additional domain inputs. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
variable {t ε : ℝ}

/-- Ordinary Gagliardo–Nirenberg inequality on H¹₀ at q=2/t.
The explicit membership avoids using a real-valued infinite norm. -/
def Gagliardo (Ω : Polygon) (t A : ℝ) :=
  ∀ u ∈ dir Ω, u ∈ finiteAt Ω Plane t ∧
    normAt t u ≤ A*‖u‖^t*‖grad Ω u‖^(1-t)

/-- The velocity inequality in the abstract norm conventions. -/
theorem Gagliardo.velocity (a : Gagliardo Ω t A) (hs : strong Ω ≤ bounded Ω) :
    VelocityGN (fields hs) t A := fun v hv => (a v hv).2

/-- Two-dimensional Gagliardo–Nirenberg and Agmon inputs for
ordinary strong fields. Only the indicated fixed exponent is needed.
See Nirenberg (1959), Theorem on p. 125, by extension from Ω. -/
structure StrongBounds (Ω : Polygon) (ε A : ℝ) : Prop where
  /-- Common upper constant. -/
  one : 1 ≤ A
  /-- No-slip velocity interpolation at q=2/(1-ε). -/
  velocity : Gagliardo Ω (1-ε) A
  /-- H² implies boundedness. -/
  boundedness : strong Ω ≤ bounded Ω
  /-- Agmon's inequality at the L² and H² endpoints. -/
  agmon : ∀ x ∈ strong Ω, (normAt 0 x)^2 ≤ A*‖x‖*strongNorm x
  /-- Gradient interpolation at q=2/ε. -/
  gradient : ∀ x ∈ strong Ω, grad Ω x ∈ finiteAt Ω Tensor ε ∧
    normAt ε (grad Ω x) ≤ A*(strongNorm x)^(1-ε)*‖grad Ω x‖^ε

/-- First-order interpolation from the negative Laplacian pairing. -/
theorem first_bound (hd : TraceDensity Ω) (hu : u ∈ strong Ω) (ha : 1 ≤ A) :
    ‖grad Ω u‖^2 ≤ A*‖u‖*strongNorm u := by
  rw [← real_inner_self_eq_norm_sq,laplace_parts hd hu hu.1,real_inner_comm]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans (mul_le_mul
    (le_mul_of_one_le_left (norm_nonneg u) ha) ((norm_neg _).le.trans (laplace_bound u))
    (norm_nonneg _) (by have := zero_le_one.trans ha; positivity))

/-- All field estimates for the nonlinear integral, at an arbitrary
admissible loss exponent. Every application of Hölder has both
finite-exponent memberships in the indicated order. -/
theorem StrongBounds.fields_estimates (a : StrongBounds Ω ε A) (hd : TraceDensity Ω)
    (he : ε ∈ Ioo (0:ℝ) (1/2)) :
    FieldEstimates (fields a.boundedness) (helm Ω) ε A := by
  have he₁ : ε ∈ Icc (0:ℝ) 1 := ⟨he.1.le,by linarith [he.2]⟩
  have he₂ : 1-ε ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr he₁.2,sub_le_self _ he₁.1⟩
  refine ⟨a.one,fun _ hu _ hr hr' => normAt_interpolate hu ⟨hr,hr'⟩,?_,
    fun x hx => (a.gradient x hx).2,a.agmon,fun _ hu => first_bound hd hu a.one,
    fun _ hu v _ w hw => advect_test hu v he₁ (a.velocity w hw).1,?_,?_,skew hd⟩
  · intro v hv
    simpa only [sub_sub_cancel] using (a.velocity v hv).2
  · intro u hu v hv w hw
    have hg : grad Ω v ∈ finiteAt Ω Tensor (1-(1-ε)) := by
      rw [sub_sub_cancel]
      exact (a.gradient v hv).1
    simpa only [sub_sub_cancel] using
      advect_dual hu (v := v) he₂ hg (a.velocity w hw).1
  · intro u hu v hv w
    have hg : grad Ω v ∈ finiteAt Ω Tensor (1-(1-ε)) := by
      rw [sub_sub_cancel]
      exact (a.gradient v hv).1
    have hh := advect_bound (v := v) he₂ hu hg
    rw [sub_sub_cancel] at hh
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))

end CNSAV.Domain
