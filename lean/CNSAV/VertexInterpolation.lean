import CNSAV.GluedWeak
import CNSAV.VertexValues
import CNSAV.Components
import CNSAV.PressureAffine
import CNSAV.NodalVelocity

/-! Construct global affine mass fields, including the Dirichlet weak graph and the unconstrained scalar graph. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {n : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {E : Type*} [NormedAddCommGroup E]
    {j : Fin 2} {b : Bool} {u w : Scalar Ω} {f : Plane → ℝ} {p : Fin n → Plane → ℝ}

/-- Assemble the two ordinary partial derivatives of a glued scalar.
With the zero exterior condition the same construction gives the Dirichlet graph. -/
theorem glued_first (hs : ∀ i, ContDiff ℝ ∞ (p i))
    (hf : ∀ i, EqOn f (p i) (mesh.elem i).cell)
    (hb : b=true → ∀ x ∉ Ω.region, f x=0)
    (hu : ∀ i, rep u =ᵐ[volume.restrict (interior (mesh.elem i).cell)] p i) :
    u ∈ scalarFirst Ω b := by
  choose w hw using fun j => continuous_pieces mesh
    (P := fun i x => fderiv ℝ (p i) x (axis j))
    (fun i => ((hs i).continuous_fderiv (by simp)).clm_apply continuous_const)
  refine ⟨assemble w,fun j => ?_⟩
  rw [coord_assemble]
  exact glued_diff hs hf hb hu (hw j)

/-- For arbitrary scalar vertex data, return the continuous affine
finite element and its polynomial on every triangle. -/
theorem vertex_scalar (mesh : Triangulation Ω n h A) (f : Plane → ℝ) :
    ∃ q : Scalar Ω, AffineScalar mesh q ∧ ∀ i,
      rep q =ᵐ[volume.restrict (interior (mesh.elem i).cell)] (mesh.elem i).interpolate f := by
  have hs (i) := ((mesh.elem i).interpolate_scalar f).smooth
  obtain ⟨q,hq⟩ := continuous_pieces mesh (fun i => (hs i).continuous)
  exact ⟨q,⟨glued_first hs (mesh.vertexField_eq f) (by simp) hq,
    fun i => ⟨_,(mesh.elem i).interpolate_scalar f,hq i⟩⟩,hq⟩

/-- A velocity with a continuous no-slip representative has a
nodal interpolant in the actual zero-trace graph. -/
theorem vertex_velocity (mesh : Triangulation Ω n h A) {v : Velocity Ω} {f : Plane → Plane}
    (hc : ContinuousOn f (closure Ω.region)) (hz : ∀ x ∉ Ω.region, f x=0)
    (he : f =ᵐ[area Ω] v) :
    ∃ w ∈ dir Ω, Nodal mesh v w ∧ ∀ i,
      rep w =ᵐ[volume.restrict (interior (mesh.elem i).cell)] (mesh.elem i).interpolate f := by
  have hs (i) := ((mesh.elem i).interpolate_field f).smooth
  obtain ⟨w,hw⟩ := continuous_pieces mesh (fun i => (hs i).continuous)
  refine ⟨w,?_,⟨f,hc,he,fun i => ⟨_,(mesh.elem i).interpolate_field f,
    hw i,fun _ => (mesh.elem i).interpolate_vertex f⟩⟩,hw⟩
  have h (i : Fin 2) : coord Ω i w ∈ scalarFirst Ω true := by
    apply glued_first (mesh := mesh) (p := fun k x => (mesh.elem k).interpolate f x i)
      (f := fun x => mesh.vertexField f x i) (fun k => (contDiff_piLp _).mp (hs k) i)
    · exact fun k _ hx => congrArg (fun a : Plane => a i) (mesh.vertexField_eq f k hx)
    · intro _ x hx
      rw [mesh.vertexField_zero hz hx]
      rfl
    · intro k
      exact EventuallyEq.trans (ae_restrict_of_ae (coord_rep w i))
        ((hw k).mono fun _ hh => congrArg (fun a : Plane => a i) hh)
  refine ⟨assemble (fun p : Fin 2 × Fin 2 => coord Ω p.2 (gradQ Ω (coord Ω p.1 w))),
    fun i j => ?_⟩
  rw [coord_assemble]
  exact scalar_trace (h i) j

end CNSAV.Domain
