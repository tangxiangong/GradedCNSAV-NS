import CNSAV.TraceBalance

/-! Equivalence of the pointwise normal and weak mass descriptions of the entire solenoidal RT₁ space. -/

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

/-- Normal continuity and zero boundary values imply the full
weak solenoidal condition for all scalar H¹ tests. -/
theorem FluxForm.free (h : FluxForm mesh v) : v ∈ Domain.free Ω := by
  obtain ⟨Y,hn,h⟩ := h
  have hd (i) :
      rep (0 : Scalar Ω) =ᵐ[volume.restrict (interior (mesh.elem i).cell)] divPoint (Y i) := by
    filter_upwards [ae_restrict_of_ae (rep_zero (Ω := Ω) (E := ℝ))] with x hx
    rw [(h i).2.1,hx]
    rfl
  have hz : NormalZero v 0 := by
    apply normal_of_smooth
    intro φ p b hφ hp hb
    rw [eq_neg_iff_add_eq_zero,piecewise_green mesh (fun i => (h i).1.smooth)
      (fun i => (h i).2.2) hd hφ hp hb]
    exact hn.cancel (fun i => (h i).1.smooth.continuous) hφ.continuous
  exact free_iff.mpr fun p hp => by rw [hz p hp,inner_zero_left,neg_zero]

/-- The polynomial space and all interface conditions are equivalent
to the exact constraint used in the mass orthogonal projection. -/
theorem flux_iff :
    RTShape mesh (rep v) ∧ v ∈ Domain.free Ω ↔ FluxForm mesh v := by
  refine ⟨fun h => flux_form h.1 h.2,fun h => ⟨?_,h.free⟩⟩
  obtain ⟨Y,_,h⟩ := h
  intro i
  refine ⟨_,(FEM.Polynomial.constant 0).mono (by decide),?_⟩
  intro j
  refine ⟨_,(h i).1 j,?_⟩
  filter_upwards [(h i).2.2] with x hx
  simp [hx]

/-- Orthogonality characterizes the unique projection against every
classical solenoidal RT₁ velocity, for unrestricted L² input. -/
theorem physical_flux (l : Level Ω A e) (u : Velocity Ω) :
    l.flux u=v ↔ FluxForm l.triangulation v ∧
      ∀ w, FluxForm l.triangulation w → ⟪u-v,w⟫=0 := by
  have h : FluxForm l.triangulation (l.flux u) :=
    flux_iff.mp ⟨l.rt.localShape u,helm_fixed.mp (l.rt.solenoidal u)⟩
  have ht (w) (hw : FluxForm l.triangulation w) : ⟪u-l.flux u,w⟫=0 :=
    l.rt.test u _ (flux_iff.mpr hw).1 (helm_fixed.mpr hw.free)
  constructor
  · rintro rfl
    exact ⟨h,ht⟩
  rintro ⟨hv,he⟩
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have ha : l.flux u-v=(u-v)-(u-l.flux u) := by abel
  nth_rw 1 [ha]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,he _ h,he _ hv,ht _ h,ht _ hv,sub_self]

end Conforming

end CNSAV.Domain
