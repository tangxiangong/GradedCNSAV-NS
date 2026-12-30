import CNSAV.EdgeBubbles
import CNSAV.CellAreas

/-! The zeroth moment of a quadratic edge bubble controls a fixed fraction of the squared maximum diameter. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}
open scoped Classical
variable {D : Set Plane} {I : Set (Fin n)} {i₁ i₂ i₃ : Fin n} {k₁ k₂ k₃ : Fin 3}

/-- Integrate the quadratic product on the open physical element. -/
noncomputable def moment (T : Triangle) (x y : Plane) :=
  ∫ z in interior T.cell, edgeShape T x y z

/-- Integrability of continuous scalar functions on each open triangle. -/
theorem integrable_cell (T : Triangle) (hf : Continuous F) :
    IntegrableOn F (interior T.cell) :=
  (hf.continuousOn.integrableOn_compact T.compact).mono_set interior_subset

/-- Integrability of the moment density, without any endpoint or
neighbor assumptions. -/
theorem shape_int (T : Triangle) (x y : Plane) :
    IntegrableOn (edgeShape T x y) (interior T.cell) :=
  integrable_cell T (edgeShape_poly T x y).smooth.continuous

/-- Lower bound on the moment on each incident element. -/
theorem Ends.moment_lower (p : Ends T x y) (hs : T.Shape h A) :
    minMoment A*h^2 ≤ moment T x y := by
  apply (area_lower hs).trans
  rw [← mean_identity]
  exact setIntegral_mono_on (integrable_cell _ T.bubble_poly.smooth.continuous)
    (shape_int _ _ _) isOpen_interior.measurableSet (fun _ hz => (shape_range p (interior_subset hz)).1)

/-- Upper bound on the moment with no dependence on the shape constant. -/
theorem Ends.moment_upper (p : Ends T x y) (hd : diam T.cell ≤ h) (hh : 0 < h) :
    moment T x y ≤ AffinePressure.disk*h^2 := by
  apply le_trans _ (area_upper hd hh)
  have hfin := ((measure_mono interior_subset).trans_lt
    (T.compact.measure_lt_top (μ := volume))).ne
  have he := setIntegral_mono_on (shape_int T x y) (integrableOn_const (C := (1:ℝ)) hfin)
    isOpen_interior.measurableSet (fun _ hz => (shape_range p (interior_subset hz)).2.2)
  simpa [setIntegral_const,smul_eq_mul,moment] using he

/-- Positive moment on both triangles, even in a corner patch. -/
theorem Ends.moment_pos (p : Ends T x y) (hs : T.Shape h A) : 0 < moment T x y :=
  (mul_pos (minMoment_pos hs.one) (sq_pos_of_pos hs.pos)).trans_le (p.moment_lower hs)

end Mixed

end CNSAV.Domain
