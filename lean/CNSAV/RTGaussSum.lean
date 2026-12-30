import CNSAV.GluedWeak
import CNSAV.RTEdgeClasses
import CNSAV.SmoothFlux

/-! Cancellation of the sum of cell fluxes of scalar functions glued with zero boundary values. -/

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

/-- Integrate a global scalar representative by partitions using arbitrary
almost-everywhere representatives of its restrictions to the open cells. -/
theorem partition_integral (mesh : Triangulation Ω n h A)
    {U : Plane → ℝ} (hi : Integrable U) (hz : ∀ x ∉ Ω.region, U x=0)
    (he : ∀ i, U =ᵐ[volume.restrict (interior (mesh.elem i).cell)] V i) :
    (∫ x, U x)=∑ i, ∫ x in interior (mesh.elem i).cell, V i x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_congr_set (open_cells mesh).symm,
    integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet) mesh.disjoint
      (fun _ => hi.integrableOn)]
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae (he i)

/-- Integrate the direction derivative over each open cell. The glued field is
globally Lipschitz by the finite convex cell cover and the zero exterior values. -/
theorem total_derivative (mesh : Triangulation Ω n h A) (hs : ∀ i, ContDiff ℝ ∞ (V i))
    (he : ∀ i, EqOn φ (V i) (mesh.elem i).cell) (hz : ∀ x ∉ Ω.region, φ x=0) (w : Plane) :
    (∑ i, ∫ x in interior (mesh.elem i).cell, fderiv ℝ (V i) x w)=0 := by
  obtain ⟨M,hm,hl⟩ := glued_lip mesh hz (fun i => ⟨_,hs i,he i⟩)
  obtain ⟨D,hD⟩ := continuous_pieces mesh (P := fun i x => fderiv ℝ (V i) x w)
    (fun i => ((hs i).continuous_fderiv (by simp)).clm_apply continuous_const)
  have h₀ (x) (hx : x ∉ Ω.region) : rep D x=0 := indicator_of_notMem hx _
  rw [← partition_integral mesh (rep_integrable D) h₀ hD]
  apply integral_glued_derivative (v := w) hz hm hl (rep_integrable D).aestronglyMeasurable
  have ha : ∀ᵐ x ∂area Ω, HasLineDerivAt ℝ φ (rep D x) x w := by
    apply cells_ae mesh
    intro i
    filter_upwards [hD i,ae_restrict_mem isOpen_interior.measurableSet] with x hd hx
    have e : φ =ᶠ[𝓝 x] V i :=
      Eventually.mono (mem_interior_iff_mem_nhds.mp hx : ∀ᶠ y in 𝓝 x, y ∈ (mesh.elem i).cell)
        fun _ hy => he _ hy
    rw [hd]
    exact (((hs i).differentiable (by simp) x).hasFDerivAt.congr_of_eventuallyEq e).hasLineDerivAt w
  have hn : ∀ᵐ x ∂volume, x ∉ frontier Ω.region :=
    ae_iff.mpr (by simpa using Ω.convex.addHaar_frontier volume)
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp ha,hn] with x hx hn
  by_cases hi : x ∈ Ω.region
  · exact hx hi
  have hh : x ∉ closure Ω.region := fun h => hn ⟨h,fun h' => hi (interior_subset h')⟩
  have hh' : φ =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hh] with y hy
    exact hz _ (fun h => hy (subset_closure h))
  rw [h₀ x hi]
  exact ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq hh').hasLineDerivAt w

/-- The integrated outward normal of any glued scalar vanishing outside the
polygon cancels, even before identifying pairs of incident edges. -/
theorem gauss_sum (mesh : Triangulation Ω n h A) (hs : ∀ i, ContDiff ℝ ∞ (V i))
    (he : ∀ i, EqOn φ (V i) (mesh.elem i).cell) (hz : ∀ x ∉ Ω.region, φ x=0) (w : Plane) :
    (∑ e, ⟪w,outward mesh e⟫*(∫ t in (0:ℝ)..1, V e.1 (param mesh e t)))=0 := by
  have h := total_derivative mesh hs he hz w
  simp_rw [Triangle.boundary_derivative _ (hs _)] at h
  rw [Fintype.sum_prod_type]
  exact h

end Raviart

end CNSAV.Domain
