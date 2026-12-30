import CNSAV.WeakPrimitive
import CNSAV.AffinePrimitive
import CNSAV.InteriorDensity

/-! Equality of the solenoidal RT₁ space and the curls of zero-trace conforming quadratics. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {T : Triangle} {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {φ ψ : Plane → ℝ} {f : Plane → Plane} {r : Fin 2 → Plane → ℝ}

/-- The conforming quadratic stream space in its H¹₀ realization. -/
def QuadraticStream (mesh : Triangulation Ω n h A) (q : Scalar Ω) :=
  q ∈ scalarFirst Ω true ∧ ∀ i, LocalPoly (mesh.elem i) 2 (rep q)

/-- Every zero-trace stream generating an RT₁ field is piecewise
quadratic. No pointwise trace representative is assumed. -/
theorem stream_degree (hq : q ∈ scalarFirst Ω true)
    (hs : RTShape mesh (rep (rotation Ω (gradQ Ω q)))) :
    QuadraticStream mesh q := by
  have hv := rotated_free (trace_density Ω) hq
  have ha := rt_affine hv hs
  refine ⟨hq,fun i => ?_⟩
  obtain ⟨f,hf,he⟩ := Cellwise.represent ha i
  obtain ⟨p,hp,h⟩ := affine_primitive hf (affine_zero_trace hv (mesh.inside i) hf he)
  apply local_primitive hq hp
  intro j
  filter_upwards [he,ae_restrict_of_ae (rotated_rep₀ (gradQ Ω q)),
    ae_restrict_of_ae (rotated_rep₁ (gradQ Ω q))] with x hx h₀ h₁
  change rep (rotation Ω (gradQ Ω q)) x 0= -rep (gradQ Ω q) x 1 at h₀
  change rep (rotation Ω (gradQ Ω q)) x 1=rep (gradQ Ω q) x 0 at h₁
  rw [hx] at h₀ h₁
  fin_cases j
  · exact h₁.symm.trans (h x).1.symm
  · change rep (gradQ Ω q) x 1=fderiv ℝ p x (axis 1)
    rw [(h x).2,h₀,neg_neg]

/-- The curl of a conforming quadratic lies in the RT₁ space
with the full normal and divergence conditions. -/
theorem QuadraticStream.rt (hq : QuadraticStream mesh q) :
    RTShape mesh (rep (rotation Ω (gradQ Ω q))) ∧ rotation Ω (gradQ Ω q) ∈ free Ω := by
  refine ⟨fun i => ?_,rotated_free (trace_density Ω) hq.1⟩
  obtain ⟨p,hp,he⟩ := hq.2 i
  have hd (j : Fin 2) := (weak_axis hq.1 j).local_eq (coord_integrable _ _) isOpen_interior
    (subset_univ _) hp.smooth he
  have hg (j : Fin 2) := hp.drop (axis j) (m := 1) (le_refl _)
  refine ⟨_,(FEM.Polynomial.constant 0).mono (by decide),?_⟩
  intro j
  fin_cases j
  · refine ⟨_,(hg 1).scale (-1),?_⟩
    filter_upwards [hd 1,ae_restrict_of_ae (rotated_rep₀ (gradQ Ω q))] with z hz h
    simpa [hz] using h
  · refine ⟨_,hg 0,?_⟩
    filter_upwards [hd 0,ae_restrict_of_ae (rotated_rep₁ (gradQ Ω q))] with z hz h
    simpa [hz] using h

/-- The two realizations give the same vector space. The scalar
potential has no additive freedom because of the zero trace. -/
theorem rt_stream_iff :
    RTShape mesh (rep v) ∧ v ∈ free Ω ↔
      ∃! q, QuadraticStream mesh q ∧ rotation Ω (gradQ Ω q)=v := by
  constructor
  · rintro ⟨hs,hv⟩
    obtain ⟨q,⟨hq,he⟩,hu⟩ := stream_exists hv
    subst v
    exact ⟨q,⟨stream_degree hq hs,rfl⟩,fun z hz => hu z ⟨hz.1.1,hz.2⟩⟩
  · rintro ⟨q,⟨hq,rfl⟩,_⟩
    exact hq.rt

end CNSAV.Domain
