import CNSAV.RTLocalErrors
import CNSAV.RTWeakNormal
import CNSAV.RTPhysicalShape
import CNSAV.RTAssembly
import CNSAV.MorreyTrace

/-! Construction of the canonical RT₁ family on the given conforming affine triangulations. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e k : Fin n × Fin 3} {V : Fin n → Plane → ℝ}
variable {Y : Fin n → Plane → Plane} {u b : Velocity Ω} {p q : Scalar Ω}
variable {C : ℝ}

/-- The representative of the assembled interpolant has the required broken
polynomial structure, with the same radial scalar in both components. -/
theorem shape (mesh : Triangulation Ω n h A)
    (hb : ∀ i, rep b =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
      interpolant (mesh.elem i) f) : RTShape mesh (rep b) := by
  intro i
  obtain ⟨φ,hφ,h⟩ := physical_shape (mesh.elem i) f
  refine ⟨φ,hφ,?_⟩
  intro j
  obtain ⟨ψ,hψ,e⟩ := h j
  refine ⟨ψ,hψ,?_⟩
  filter_upwards [hb i] with x hx
  simp only [hx,e]

/-- A single family of physical polynomials satisfies all RT equations,
the H₀(div) identity and both local estimates. The ordinary half-order
embedding is used only to recover the continuous no-slip representative. -/
theorem canonical_family (a : OrdinaryInterpolation Ω (1/2) C) (hc : 0 ≤ C) (κ : ℝ) :
    ∃ A, κ ≤ A ∧ CanonicalFamily Ω κ A := by
  obtain ⟨A,hA,h⟩ := local_errors Ω κ
  refine ⟨A,hA,?_⟩
  intro n h₀ mesh ht u hu
  obtain ⟨f,hf,hz,he⟩ := a.nodal_values hc hu
  obtain ⟨b,q,hb,hq⟩ := closed_field mesh hf hz
  have err (i) := h mesh i (ht i) u b f hu hf he (hq i)
  refine ⟨b,q,fun _ => f,fun i => interpolant (mesh.elem i) f,
    hb,shape mesh hq,?_,?_,?_,fun i => (err i).1,fun i => (err i).2⟩
  · exact fun i => ⟨hf.continuousOn,ae_restrict_of_ae_restrict_of_subset
      (mesh.inside i) (he.trans (rep_ae u).symm)⟩
  · exact fun i => ⟨(polynomial_smooth _ _).continuous.continuousOn,(hq i).symm⟩
  · exact ⟨fun i => face_moment (mesh.elem i) hf,fun i => cell_moment (mesh.elem i) hf⟩

end Raviart

end CNSAV.Domain
