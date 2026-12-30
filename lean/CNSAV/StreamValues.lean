import CNSAV.VelocityTraces
import CNSAV.ProjectionPoisson
import CNSAV.RTWeakNormal

/-! A pointwise conforming quadratic stream for every solenoidal RT₁ field. -/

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

/-- The scalar stream inherits the pointwise trace result by inclusion
as one component of a quadratic velocity. -/
theorem stream_values (hq : QuadraticStream mesh q) :
    ∃ (φ : Plane → ℝ) (P : Fin n → Plane → ℝ),
      Continuous φ ∧ (∀ x ∉ Ω.region, φ x=0) ∧ ∀ i, FEM.Polynomial 2 (P i) ∧
        EqOn φ (P i) (mesh.elem i).cell ∧
        rep q =ᵐ[volume.restrict (interior (mesh.elem i).cell)] P i := by
  let u := insertField Ω (0 : Fin 2) q
  have hu : u ∈ dir Ω := ⟨_,(scalar_trace hq.1).insert 0⟩
  have hr (j : Fin 2) : (fun x => rep u x j) =ᵐ[volume] rep (if j=0 then q else 0) := by
    rw [← coord_insert q j 0]
    exact (coord_rep _ _).symm
  have hv : VelocityShape mesh .taylorHood (rep u) := by
    intro i j
    by_cases he : j=0
    · obtain ⟨ψ,hψ,h⟩ := hq.2 i
      exact ⟨ψ,hψ,EventuallyEq.trans (ae_restrict_of_ae (hr j)) (by rw [if_pos he]; exact h)⟩
    · refine ⟨_,(FEM.Polynomial.constant 0).mono (by decide),?_⟩
      exact ae_restrict_of_ae ((hr j).trans (by rw [if_neg he]; exact rep_zero))
  obtain ⟨f,hf,hz,ha,hp⟩ := velocity_iff.mp ⟨hu,hv⟩
  choose P hs hh using fun i => hp i 0
  refine ⟨fun x => f x 0,P,by fun_prop,fun x hx => by change f x 0=0; rw [hz x hx]; rfl,
    fun i => ⟨hs i,hh i,?_⟩⟩
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,cell_rep mesh u i,
    ae_restrict_of_ae (hr 0),ae_restrict_of_ae_restrict_of_subset (mesh.inside i) ha]
    with x hx hu' hq' he'
  simp only [if_true] at hq'
  rw [← hq',hu',← he']
  exact hh i (interior_subset hx)

end Conforming

end CNSAV.Domain
