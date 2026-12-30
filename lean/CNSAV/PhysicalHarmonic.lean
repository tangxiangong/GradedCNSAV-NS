import CNSAV.OrdinaryPlane
import CNSAV.ConcreteCartesian
import CNSAV.FractionalFatou
import CNSAV.PlaneFactors

/-! The whole-plane and polygonal inputs to the fractional multiplication argument from ordinary single-field estimates and scalar Kato–Ponce. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable (B : Radii Ω) (a : OrdinaryPlane r C) (p : SmoothPotential r C)
  (hc : 1 ≤ C) (ha : planeCost C ≤ A) (hr : r ∈ Ioo (0:ℝ) (1/2))
include a p hc ha hr

/-- Instantiate the plane inequalities, including the exact
homogeneous scaling and the L∞ endpoint of multiplication. -/
theorem plane_norms :
    PlaneNorms (planeMaps B) (potentials r) (wholeLow r) (wholeHigh r) r A := by
  have h₀ := zero_le_one.trans hc
  have h := (planeCost_lower h₀).trans ha
  refine ⟨hc.trans h,?_,fun _ hx _ hy => smooth_componentMul hx hy,?_,?_,?_,?_,
    fun _ _ => le_add_of_nonneg_right (norm_nonneg _),?_,?_,?_,?_,a.smoothLow,a.smoothHigh⟩
  · intro z hz
    obtain ⟨_,he,hf⟩ := p.equivalence z hz
    exact ⟨he.trans (mul_le_mul_of_nonneg_right h ((potentials r).pos _ _)),
      hf.trans (mul_le_mul_of_nonneg_right h ((wholeLow r).nonneg _))⟩
  · intro z hz
    exact (a.low z hz).2.trans (mul_le_mul_of_nonneg_right h ((wholeLow r).nonneg _))
  · exact finite_factors B a p h₀ h ⟨hr.1,by linarith only [hr.2]⟩
  · intro z hz
    have ht : C*separationCost ≤ A := (le_max_right _ _).trans ha
    apply (a.high z hz).2.trans
    apply (mul_le_mul_of_nonneg_left (high_separate hr.1 hz) h₀).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht (add_nonneg (norm_nonneg _) (norm_nonneg _))
  · intro z _
    exact le_trans (le_add_of_nonneg_left (norm_nonneg (wholeGradient z)))
      (le_add_of_nonneg_left (norm_nonneg z))
  · intro z hz
    exact ⟨hz.1,le_add_of_nonneg_right (norm_nonneg _),
      add_le_add le_rfl (le_add_of_nonneg_right (norm_nonneg _))⟩
  · intro z hz s hp
    obtain ⟨hm,he⟩ := scaleAt_high 0 hp hz
    refine ⟨hm,?_,scaleAt_norm _ hp _,he⟩
    change planeLp 0 (scaleAt 0 s Plane z)=planeLp 0 z
    rw [planeLp,planeLp,index_zero,scaleAt_sup _ hp]
  · intro x hx y hy
    exact planeLp_add (a.high x hx).1 (a.high y hy).1
  · intro x hx y _ j
    exact componentMul_bound (a.high x hx).1 y j

/-- The harmonic part of the polygon analysis now makes no use
of an assumed product estimate for nonsmooth fields. -/
theorem harmonic (hs : strong Ω ≤ bounded Ω) (i : OrdinaryInterpolation Ω r C)
    (go : GrafakosOh r C) :
    Harmonic (planeMaps B) (fields hs) (sobolev Ω r) (potentials r) (derivative Ω)
      (wholeLow r) (wholeHigh r) r A :=
  ⟨cartesian B hs (hc.trans ((planeCost_lower (zero_le_one.trans hc)).trans ha)) i hr.1,
    plane_norms B a p hc ha hr,
    smooth_rule p go (zero_le_one.trans hc) ((le_max_left _ _).trans ha),
    a.lowCore,a.highCore,fractional_closed _ _ _⟩

end CNSAV.Domain
