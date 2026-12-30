import CNSAV.MixedWeights
import Mathlib.Order.Interval.Set.Infinite

/-! Segments crossing between two open sets in the plane while missing a prescribed finite set. -/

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

private theorem transverse (x y : Plane) :
    ∃ (L : Plane →ₗ[ℝ] ℝ) (v : Plane), L x=L y ∧ L v=1 := by
  let P := fun i => (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).toLinearMap
  by_cases h : x 0=y 0
  · exact ⟨P 0,axis 0,h,by simp [P,axis]⟩
  refine ⟨P 1-((x 1-y 1)/(x 0-y 0)) • P 0,axis 1,?_,by simp [P,axis]⟩
  change x 1-(x 1-y 1)/(x 0-y 0)*x 0=y 1-(x 1-y 1)/(x 0-y 0)*y 0
  field_simp [sub_ne_zero.mpr h]
  ring

/-- Two arbitrary open cells admit a connecting segment missing the
entire finite set D. A common translation in a transverse direction
avoids all exceptional offsets, including those at the endpoints. -/
theorem avoid_finite (T U : Triangle) (hd : D.Finite) :
    ∃ x ∈ T.cell, ∃ y ∈ U.cell, ∀ z ∈ segment ℝ x y, z ∉ D := by
  obtain ⟨x,hx⟩ := T.open_nonempty
  obtain ⟨y,hy⟩ := U.open_nonempty
  obtain ⟨L,v,e,p⟩ := transverse x y
  have h (T : Triangle) (x : Plane) (hx : x ∈ interior T.cell) :
      ∀ᶠ t : ℝ in 𝓝 0, x+t • v ∈ T.cell := by
    have he : Continuous (fun t : ℝ => x+t • v) := by fun_prop
    exact (he.tendsto 0).eventually (show T.cell ∈ 𝓝 (x+(0:ℝ) • v) by
      simpa using mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ((h T x hx).and (h U y hy))
  obtain ⟨t,ht,hn⟩ := (Ioo_infinite hr).exists_notMem_finite
    (hd.image (fun u => L u-L x))
  have ht' : t ∈ ball (0:ℝ) r := by
    simpa [mem_ball,Real.dist_eq,abs_of_pos ht.1] using ht.2
  refine ⟨_,(hs ht').1,_,(hs ht').2,?_⟩
  rintro _ ⟨a,b,_,_,hab,rfl⟩ hz
  apply hn
  refine ⟨_,hz,?_⟩
  simp only [map_add,map_smul,smul_eq_mul,e,p]
  rw [← add_mul,hab]
  ring

end Mixed

end CNSAV.Domain
