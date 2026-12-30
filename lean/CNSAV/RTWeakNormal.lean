import CNSAV.RTSmoothGreen
import CNSAV.RTSmoothBound

/-! Extension of the no-flux identity to every H¹ scalar test on the original convex polygon. -/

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

/-- Smooth functions obtained by inward averaging have the correct mass gradient
on the physical polygon. Strong convergence allows arbitrary H¹ tests in the end. -/
theorem normal_of_smooth
    (identity : ∀ {φ : Plane → ℝ} {p : Scalar Ω} {b : Velocity Ω}, ContDiff ℝ ∞ φ →
      p =ᵐ[area Ω] φ → b =ᵐ[area Ω] nabla φ → ⟪u,b⟫= -⟪q,p⟫) :
    NormalZero u q := by
  intro p hp
  obtain ⟨B⟩ := Ω.radii
  have ht := InteriorZoom.factor_limit.smul (InteriorZoom.approx_limit B (gradQ Ω p))
  rw [one_smul] at ht
  have h₁ := (tendsto_const_nhds (x := u)).inner (𝕜 := ℝ) ht
  have h₂ := (tendsto_const_nhds (x := q)).inner (𝕜 := ℝ) (InteriorZoom.approx_limit B p)
  refine tendsto_nhds_unique h₁ (h₂.neg.congr' (Eventually.of_forall fun n => ?_))
  have he : (InteriorZoom.factor n • InteriorZoom.approx B n (gradQ Ω p) : Velocity Ω)
      =ᵐ[area Ω] nabla (InteriorZoom.smooth B.center B.a n (spread Ω ℝ p)) := by
    filter_upwards [Lp.coeFn_smul (InteriorZoom.factor n)
      (InteriorZoom.approx B n (gradQ Ω p)),InteriorZoom.approx_ae B n (gradQ Ω p),
      ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet] with x h₀ hx hi
    rw [h₀,Pi.smul_apply,hx,InteriorZoom.approx_gradient B hp n hi]
  exact (identity (InteriorZoom.regular B.center B.pos n _)
    (InteriorZoom.approx_ae B n p) he).symm

/-- Matching moment traces of the interpolant yield the full weak
zero-normal identity for the actual cellwise divergence. -/
theorem weak_normal (mesh : Triangulation Ω n h A) (hf : Continuous f)
    (hz : ∀ x ∉ Ω.region, f x=0)
    (hu : ∀ i, rep u =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
      interpolant (mesh.elem i) f)
    (hq : ∀ i, rep q =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
      divPoint (interpolant (mesh.elem i) f)) : NormalZero u q :=
  normal_of_smooth (smooth_green mesh hf hz hu hq)

/-- The element polynomials and their interior divergences determine mass
fields satisfying the full weak H₀(div) identity. -/
theorem closed_field (mesh : Triangulation Ω n h A) (hf : Continuous f)
    (hz : ∀ x ∉ Ω.region, f x=0) :
    ∃ (u : Velocity Ω) (q : Scalar Ω), NormalZero u q ∧
      ∀ i, rep u =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
        interpolant (mesh.elem i) f := by
  obtain ⟨u,hu⟩ := continuous_pieces mesh
    (fun i => (polynomial_smooth (mesh.elem i) f).continuous)
  obtain ⟨q,hq⟩ := continuous_pieces mesh
    (fun i => divergence_continuous (polynomial_smooth (mesh.elem i) f))
  exact ⟨u,q,weak_normal mesh hf hz hu hq,hu⟩

end Raviart

end CNSAV.Domain
