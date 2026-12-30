import CNSAV.PatchEnergy
import CNSAV.PatchInverse
import CNSAV.MixedStability

/-! Uniform discrete inf-sup estimates for Taylor–Hood and MINI on the full class of conforming shape-regular quasi-uniform triangulations with at least three cells. -/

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

/-- The selected quadratic test yields the required divergence
quotient when the mesh-scaled pressure gradient dominates. -/
theorem patch_large (hc : 0 < C) (ref : PolynomialConstant P)
    (hq : AffineScalar mesh q) (hn : q ≠ 0) (hnc : 3 ≤ n)
    (hl : ‖q‖ ≤ 12*C*(h*‖gradQ Ω q‖)) :
    1/patchCost A P C ≤ sSup (ratios mesh .taylorHood q) := by
  obtain ⟨F,G,hg⟩ := continuous_data hq
  choose J hj using select_interface mesh hnc (F := F) (G := G) (fun i => (hg i).2)
  obtain ⟨v,hv,hs,he⟩ := patch_velocity J G
  have h₁ := patch_energy J (q := q) (fun i => (hg i).1) he
  have h₂ := recover_gradient J (q := q) (fun i => (hg i).1) hj
  have h₃ := patch_inverse hv hs ref (patch_mass J he)
  have ha := (mesh.shape ⟨0,by omega⟩).one
  have hd := disk_positive
  have hr : 0 < h*‖gradQ Ω q‖ :=
    pos_of_mul_pos_right ((norm_pos_iff.mpr hn).trans_le hl) (by positivity)
  have ht : 0 < ⟪gradQ Ω q,v⟫ := by
    rw [h₁]
    exact pos_of_mul_pos_right ((sq_pos_of_pos hr).trans_le h₂) (by positivity)
  have eq : ⟪divergence Ω (-v),q⟫=⟪gradQ Ω q,v⟫ := by
    rw [map_neg,inner_neg_left,by_parts hq hv,neg_neg]
  refine witness ((dir Ω).neg_mem hv) (reverse hs) (patchCost_pos ha ref.vector.one C)
    (eq.symm ▸ ht) ?_
  rw [map_neg,norm_neg,eq,h₁]
  exact patch_quotient hl h₂ h₃

/-- On every conforming mesh with at least three triangles the
inf-sup lower bound is chosen before the mesh and before the choice
of element. MINI needs no restriction on the number of cells.
There is no condition on the number of interior vertices. -/
theorem all_meshes (Ω : Polygon) (ha : 1 ≤ A) :
    ∃ β : ℝ, 0 < β ∧ ∀ (e : Element) (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h A),
      (e=.taylorHood → 3 ≤ n) → InfSup mesh e β := by
  obtain ⟨b,hb,hu⟩ := uniform Ω ha
  obtain ⟨C,hc,ht⟩ := continuous_divergence Ω
  obtain ⟨P,ref⟩ := polynomial_constant
  have hp := patchCost_pos ha ref.vector.one C
  have ha' := zero_lt_one.trans_le ha
  refine ⟨min b (min (1/(96*A*C)) (1/patchCost A P C)),by positivity,?_⟩
  intro e n h mesh he q hq hm hn
  cases e with
  | mini =>
    exact (min_le_left _ _).trans
      (hu .mini n h mesh (fun h => by cases h) q hq hm hn)
  | taylorHood =>
    apply (min_le_right _ _).trans
    rcases le_total (12*C*(h*‖gradQ Ω q‖)) ‖q‖ with hl|hl
    · exact (min_le_left _ _).trans (small ht hc hq hm hn _ hl)
    · exact (min_le_right _ _).trans (patch_large hc ref hq hn (he rfl) hl)

end Mixed

end CNSAV.Domain
