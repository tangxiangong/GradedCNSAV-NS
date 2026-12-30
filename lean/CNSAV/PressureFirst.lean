import CNSAV.PressureAverage
import CNSAV.PressurePair
import CNSAV.PressureVertex
import CNSAV.ElementAnalysis

/-! Global first-order mass estimate without vertex evaluations of the original Sobolev field. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {i : Fin n} {ψ : Plane → ℝ}
    {X : Whole ℝ} {G : Whole (Plane →L[ℝ] ℝ)}
namespace AffinePressure

/-- The uniform coefficient contains only the diameter and area of
the fixed polygon and the absolute size of the unit displacement disk. -/
noncomputable def cost (Ω : Polygon) :=
  Real.sqrt (4*(1+diam Ω.region)^2*disk/(area Ω).real univ)

/-- The single pair-integral majorant applies at almost every base
point, for whichever triangle contains it. -/
theorem majorant (mesh : Triangulation Ω n h A)
    (hq : ∀ i, rep q =ᵐ[area (mesh.elem i).domain]
      (mesh.elem i).interpolate (values Ω h (spread Ω ℝ p))) :
    ∀ᵐ x ∂area Ω, ‖(p-q) x‖^2 ≤
      ((ratio Ω h)⁻¹^2/(area Ω).real univ)*∫ y, near Ω h (spread Ω ℝ p) x y := by
  let X := spread Ω ℝ p
  have he : X =ᵐ[area Ω] p := EventuallyEq.trans (ae_restrict_of_ae (spread_ae p)) (rep_ae p)
  apply cells_ae mesh
  intro i
  filter_upwards [hq i,cell_rep mesh q i,ae_restrict_mem isOpen_interior.measurableSet,
    ae_restrict_of_ae_restrict_of_subset (mesh.inside i) he,
    ae_restrict_of_ae_restrict_of_subset (mesh.inside i) (Lp.coeFn_sub p q)] with x hz hv hx hp hh
  let T := mesh.elem i
  rw [hh,Pi.sub_apply,← hv,hz,← hp,norm_sub_rev]
  have ha := area_positive Ω
  have hi : 0 ≤ (∫ y, near Ω h X x y) := integral_nonneg (near_nonneg _ _ _ _)
  apply scalar_bound (T := T) (interior_subset hx) _ _ 0 (by change 0 ≤ _*∫ y, near Ω h X x y; positivity)
  rintro _ ⟨v,hv,rfl⟩
  have hy : T.map v ∈ T.cell := ⟨_,subset_convexHull ℝ _ hv,rfl⟩
  have hd := (dist_le_diam_of_mem T.compact.isBounded hy
    (interior_subset hx)).trans (mesh.diameter i)
  rw [ContinuousLinearMap.zero_apply,sub_zero,div_mul_eq_mul_div]
  exact (le_div_iff₀' ha).mpr (values_error mesh.pos (diameter_bound mesh)
    (mesh.cell_subset i hy) hd X)

/-- Normalization cancels the disk area against the contraction
ratio, leaving one mesh power in the mass norm. -/
theorem cost_bound (hp : p ∈ scalarFirst Ω false) (mesh : Triangulation Ω n h A)
    (hq : ∀ i, rep q =ᵐ[area (mesh.elem i).domain]
      (mesh.elem i).interpolate (values Ω h (spread Ω ℝ p))) :
    ‖p-q‖ ≤ cost Ω*h*‖gradQ Ω p‖ := by
  obtain ⟨hi,he⟩ := near_cost hp mesh.pos
  have hv := area_positive Ω
  have hd : 0 ≤ disk := measureReal_nonneg
  have hh := mesh.pos
  have hc : 0 ≤ cost Ω := Real.sqrt_nonneg _
  let K := (ratio Ω h)⁻¹^2/(area Ω).real univ
  have hk : 0 ≤ K := by unfold K; positivity
  have hm := integral_mono_ae (mass_integrable (Lp.memLp (p-q))) (hi.const_mul K)
    (majorant mesh hq)
  rw [integral_const_mul] at hm
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mass_square]
  apply (hm.trans (mul_le_mul_of_nonneg_left he hk)).trans_eq
  unfold K ratio cost
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The averaged degrees of freedom deliver a continuous affine
scalar even for input classes with no well-defined point values. -/
theorem order_one (mesh : Triangulation Ω n h A) (ha : cost Ω ≤ A)
    (hp : p ∈ scalarFirst Ω false) :
    ∃ q, AffineScalar mesh q ∧ ‖p-q‖ ≤ A*h*(‖p‖+‖gradQ Ω p‖) := by
  obtain ⟨q,hq,he⟩ := vertex_scalar mesh (values Ω h (spread Ω ℝ p))
  have h₁ : 0 ≤ cost Ω := Real.sqrt_nonneg _
  have h₂ := h₁.trans ha
  have hh := mesh.pos
  exact ⟨q,hq,(cost_bound hp mesh he).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right ha hh.le) (le_add_of_nonneg_left (norm_nonneg _))
      (norm_nonneg _) (by positivity))⟩

end AffinePressure

end CNSAV.Domain
