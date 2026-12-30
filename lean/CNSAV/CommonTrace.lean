import CNSAV.CurlTrace

/-! Pointwise normal matching on the entire closed physical edge, including orientation reversal. -/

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
namespace Conforming
open Domain.Mixed
variable {l : Level Ω A e} {a₁ : Fin 2}

open Domain.Raviart
variable {Y : Fin n → Plane → Plane} {P : Fin n → Plane → ℝ}
    {o o' : Fin n × Fin 3} {l₁ : Fin 3}

/-- Two quadratic restrictions with the same values on one edge
have exactly the same physical normal flux, including at its endpoints. -/
theorem common_normal (T : Triangle) (l : Fin 3)
    (hp : FEM.Polynomial 2 φ) (hq : FEM.Polynomial 2 ψ)
    (he : EqOn (φ ∘ T.point l) (ψ ∘ T.point l) (Icc (0:ℝ) 1)) :
    EqOn (fun t => ⟪curlField φ (T.point l t),T.normal l⟫)
      (fun t => ⟪curlField ψ (T.point l t),T.normal l⟫) (Icc (0:ℝ) 1) := by
  have h (p : Plane → ℝ) (ha : FEM.Polynomial 2 p) :
      Continuous (fun t => ⟪curlField p (T.point l t),T.normal l⟫) :=
    ((curl_poly ha).smooth.continuous.comp (T.point_continuous l)).inner continuous_const
  have ho : EqOn (fun t => ⟪curlField φ (T.point l t),T.normal l⟫)
      (fun t => ⟪curlField ψ (T.point l t),T.normal l⟫) (Ioo (0:ℝ) 1) := by
    intro t ht
    have eq : φ ∘ T.point l =ᶠ[𝓝 t] ψ ∘ T.point l :=
      mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun _ hu => he (Ioo_subset_Icc_self hu)
    have hd := eq.deriv_eq
    rw [(tangent_derivative T l hp.smooth t).deriv,
      (tangent_derivative T l hq.smooth t).deriv] at hd
    dsimp only
    rw [normal_derivative,normal_derivative,hd]
  rw [← closure_Ioo zero_lt_one.ne]
  exact ho.closure (h φ hp) (h ψ hq)

/-- A parameter on one occurrence also has a closed unit parameter
on each other occurrence of the same geometric edge. -/
theorem other_side (he : o' ∈ incident mesh o) (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ s ∈ Icc (0:ℝ) 1, param mesh o' s=param mesh o t := by
  rcases orientations he with h|h
  · exact ⟨t,ht,by rw [h]⟩
  exact ⟨1-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,by rw [h]; simp⟩

/-- Pointwise normal continuity, and the vanishing exterior normal
component on every edge whose relative interior lies on the boundary. -/
structure NormalTraces (mesh : Triangulation Ω n h A)
    (Y : Fin n → Plane → Plane) : Prop where
  /-- The same physical normal is used on both sides. -/
  shared : ∀ o o', o' ∈ incident mesh o → ∀ t ∈ Icc (0:ℝ) 1,
    observe mesh (Y o'.1) o o' t=observe mesh (Y o.1) o o' t
  /-- Boundary values, including the end vertices of each such edge. -/
  boundary : ∀ o, (∀ t ∈ Ioo (0:ℝ) 1, param mesh o t ∉ Ω.region) → ∀ t ∈ Icc (0:ℝ) 1,
    observe mesh (Y o.1) o o t=0

end Conforming

end CNSAV.Domain
