import CNSAV.StreamForm
import CNSAV.ExteriorValue
import CNSAV.StreamTrace

/-! Every compact smooth solenoidal field on the polygon is the rotation of a compact smooth gradient. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {L : Plane → Plane →L[ℝ] ℝ} {x y z : Plane} {s t : ℝ}

/-- Normalize the global primitive outside a closed convex body
strictly inside the original domain. -/
theorem stream_test (hf : Test Ω f) (hv : hf.mass ∈ free Ω) :
    ∃ φ, Test Ω φ ∧ ∀ x, HasFDerivAt φ (streamForm (f x)) x := by
  obtain ⟨ψ,hψ,hg⟩ := stream_primitive hf.smooth (hf.solenoidal hv)
  obtain ⟨K,hc,hk,h₁,h₂⟩ := support_body hf.compact hf.inside
  obtain ⟨c,he⟩ := exterior_value hc hk (Ω.bounded.subset h₂)
    (hψ.differentiable (by simp)) (by
      intro x hx
      have hz : f x=0 := by
        by_contra hn
        exact hx (h₁ (subset_closure hn))
      rw [(hg x).fderiv,hz,map_zero])
  refine ⟨fun x => ψ x-c,⟨hψ.sub contDiff_const,?_⟩,fun x => (hg x).sub_const c⟩
  apply Subset.trans _ h₂
  apply closure_minimal _ hc
  intro x hx
  by_contra hn
  exact hx (sub_eq_zero.mpr (he x hn))

/-- Compute the mass identity from the two components of the
differential, without any boundary evaluation. -/
theorem rotate_test (hf : Test Ω f) (hφ : Test Ω φ)
    (hd : ∀ x, HasFDerivAt φ (streamForm (f x)) x) :
    rotation Ω (gradQ Ω hφ.mass)=hf.mass := by
  apply coord_ext
  intro i
  fin_cases i
  · change coord Ω 0 (rotation Ω (gradQ Ω hφ.mass))=coord Ω 0 hf.mass
    rw [rotation_zero,hφ.direction,← neg_one_smul ℝ]
    apply rep_ext
    apply ae_restrict_of_ae
    refine (rep_smul _ _).trans (EventuallyEq.trans ?_ (hf.coord 0).symm)
    filter_upwards [(hφ.along (axis 1)).representative] with x hx
    simp [hx,(hd x).fderiv,streamForm_apply,axis]
  · change coord Ω 1 (rotation Ω (gradQ Ω hφ.mass))=coord Ω 1 hf.mass
    rw [rotation_one,hφ.direction]
    apply rep_ext
    apply ae_restrict_of_ae
    refine (hφ.along (axis 0)).representative.trans (EventuallyEq.trans ?_ (hf.coord 1).symm)
    filter_upwards with x
    simp [(hd x).fderiv,streamForm_apply,axis]

/-- A smooth solenoidal velocity in the mass core is the curl
of a test whose support still lies strictly inside the polygon. -/
theorem compact_stream (hv : v ∈ core Ω Plane) (hc : v ∈ free Ω) :
    ∃ φ, ∃ hφ : Test Ω φ, rotation Ω (gradQ Ω hφ.mass)=v := by
  obtain ⟨f,hf,rfl⟩ := core_rep hv
  obtain ⟨φ,hφ,hd⟩ := stream_test hf hc
  exact ⟨φ,hφ,rotate_test hf hφ hd⟩

end CNSAV.Domain
