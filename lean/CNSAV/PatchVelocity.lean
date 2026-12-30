import CNSAV.FaceSelection
import CNSAV.MixedGluing

/-! The quadratic vector test assembled from the selected interface of each cell, with matching traces and no-slip boundary data. -/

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
variable {G : Fin n → Plane} {p₁ p₂ : Plane} {R P : ℝ}
variable (J : ∀ i, Interface mesh i)

/-- The contribution on a cell from a single incident pair. -/
noncomputable def Interface.term (a : Interface mesh i) (G : Fin n → Plane)
    (j : Fin n) (z : Plane) := a.piece j z • a.reading G

/-- The cellwise polynomial after summing all contributions to a test. -/
noncomputable def patchTest (G : Fin n → Plane) (j : Fin n) (z : Plane) :=
  ∑ i, (J i).term G j z

/-- Each individual test is exactly of admissible polynomial degree. -/
theorem Interface.poly (a : Interface mesh i) (G : Fin n → Plane) (j : Fin n) :
    PolyField 2 (a.term G j) := by
  intro k
  simp only [term,PiLp.smul_apply,smul_eq_mul,mul_comm _ (a.reading G k)]
  exact (edgeShape_poly (mesh.elem j) a.start a.stop).scale _

/-- The sum on every triangle remains in the local quadratic space. -/
theorem patch_poly (G : Fin n → Plane) (j : Fin n) :
    PolyField 2 (patchTest J G j) := by
  have he : patchTest J G j=∑ i, (J i).term G j := by
    ext z
    simp [patchTest,Finset.sum_apply]
  rw [he]
  exact (polynomialFields (Fin 2) 2).sum_mem fun i _ => (J i).poly G j

/-- Realize the local formulas by a conforming physical test in
the exact Taylor–Hood velocity space. -/
theorem patch_velocity (G : Fin n → Plane) :
    ∃ v ∈ dir Ω, VelocityShape mesh .taylorHood (rep v) ∧
      ∀ i, rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] patchTest J G i := by
  let F := fun z => ∑ i, (mesh.vertexField (hat (J i).start) z*
    mesh.vertexField (hat (J i).stop) z) • (J i).reading G
  have he (j : Fin n) : EqOn F (patchTest J G j) (mesh.elem j).cell := by
    intro z hz
    exact Finset.sum_congr rfl fun i _ => congrArg (fun t : ℝ => t • (J i).reading G)
      ((J i).agree hz)
  have hf (z) (hz : z ∉ Ω.region) : F z=0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [edge_zero (J i).first (J i).second (J i).ne hz,zero_smul]
  obtain ⟨v,hv,hw⟩ := glued_velocity mesh (fun j => (patch_poly J G j).smooth) he hf
  refine ⟨v,hv,?_,hw⟩
  intro i k
  exact ⟨_,patch_poly J G i k,(hw i).mono fun x h => congrArg (fun w : Plane => w k) h⟩

end Mixed

end CNSAV.Domain
