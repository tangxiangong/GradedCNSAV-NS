import CNSAV.GluedIntegral
import CNSAV.PieceDerivative
import CNSAV.WeakScalar

/-! Distributional derivatives of continuous piecewise smooth fields in the polygon and with zero trace. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {n : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {E : Type*} [NormedAddCommGroup E]
    {j : Fin 2} {b : Bool} {u w : Scalar Ω} {f : Plane → ℝ} {p : Fin n → Plane → ℝ}

/-- A finite family of continuous pieces defines a single mass
field with exactly those representatives on the open cells. -/
theorem continuous_pieces (mesh : Triangulation Ω n h A)
    {P : Fin n → Plane → E} (hp : ∀ i, Continuous (P i)) :
    ∃ v : Mass Ω E, ∀ i, rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] P i := by
  let q (i) := (interior (mesh.elem i).cell).indicator (P i)
  have hm : MemLp (FEM.assemble q) 2 (area Ω) := by
    apply MemLp.mono_measure (Measure.restrict_le_self (μ := volume) (s := Ω.region))
    exact memLp_finset_sum (f := q) Finset.univ fun i _ =>
      (memLp_indicator_iff_restrict isOpen_interior.measurableSet).mpr
        (compact_mass (mesh.elem i).compact (hp i))
  let v := hm.toLp (FEM.assemble q)
  have ha : rep v =ᵐ[area Ω] FEM.assemble q := (rep_ae v).trans hm.coeFn_toLp
  refine ⟨v,fun i => ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (mesh.inside i) ha,
    ae_restrict_mem isOpen_interior.measurableSet] with x hh hx
  exact hh.trans ((assemble_inside (u := q) (mesh := mesh)
    (fun _ _ hz => indicator_of_notMem hz _) i hx).trans (indicator_of_mem hx _))

/-- Integrate by parts on the glued field by translating the product
with the test. Only the finite union of edges and the boundary are discarded. -/
theorem glued_diff (hs : ∀ i, ContDiff ℝ ∞ (p i))
    (hf : ∀ i, EqOn f (p i) (mesh.elem i).cell)
    (hb : b=true → ∀ x ∉ Ω.region, f x=0)
    (hu : ∀ i, rep u =ᵐ[volume.restrict (interior (mesh.elem i).cell)] p i)
    (hw : ∀ i, rep w =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
      (fun x => fderiv ℝ (p i) x (axis j))) : Diff b j u w := by
  intro φ ht
  let P (x) := φ x*f x
  let D (x) := φ x*rep w x+fderiv ℝ φ x (axis j)*rep u x
  have h₀ : ∀ z ∉ Ω.region, P z=0 := by
    intro z hz
    by_cases h : b=true
    · exact mul_eq_zero_of_right _ (hb h z hz)
    · have ht' : tsupport φ ⊆ Ω.region := by simpa [testing,h] using ht.2.2
      exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
        (fun he => hz (ht' he))) _
  have h₁ : Integrable (fun x => φ x*rep w x) :=
    (rep_integrable w).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      ht.1.continuous ht.2.1
  have h₂ : Integrable (fun x => fderiv ℝ φ x (axis j)*rep u x) :=
    (rep_integrable u).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      ((ht.1.continuous_fderiv (by simp)).clm_apply continuous_const)
        (ht.2.1.fderiv_apply ℝ _)
  obtain ⟨M,hm,hl⟩ := glued_lip mesh h₀ (fun i =>
    ⟨_,ht.1.mul (hs i),fun x hx => congrArg (φ x * ·) (hf i hx)⟩)
  rw [eq_neg_iff_add_eq_zero,← integral_add h₁ h₂]
  apply integral_glued_derivative (D := D) (v := axis j) h₀ hm hl
    (h₁.add h₂).aestronglyMeasurable
  have ha : ∀ᵐ x ∂area Ω, HasLineDerivAt ℝ P (D x) x (axis j) := by
    apply cells_ae mesh
    intro i
    filter_upwards [hu i,hw i,ae_restrict_mem isOpen_interior.measurableSet] with x hu hw hx
    have he : P =ᶠ[𝓝 x] (φ*p i) := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
      exact congrArg (φ z * ·) (hf i hz)
    have ht' := (ht.1.differentiable (by simp) x).hasFDerivAt
    have hp' := ((hs i).differentiable (by simp) x).hasFDerivAt
    have hh := ((ht'.mul hp').congr_of_eventuallyEq he).hasLineDerivAt (axis j)
    simpa [D,hu,hw,mul_comm] using hh
  have hn : ∀ᵐ x ∂volume, x ∉ frontier Ω.region :=
    ae_iff.mpr (by simpa using Ω.convex.addHaar_frontier volume)
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp ha,hn] with x hx hn
  by_cases hi : x ∈ Ω.region
  · exact hx hi
  have he : x ∉ closure Ω.region := fun h => hn ⟨h,fun h' => hi (interior_subset h')⟩
  have hz : P =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he] with z hz
    exact h₀ z (fun h => hz (subset_closure h))
  have hh := ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).congr_of_eventuallyEq hz).hasLineDerivAt
    (axis j)
  simpa [D,rep,hi] using hh

end CNSAV.Domain
