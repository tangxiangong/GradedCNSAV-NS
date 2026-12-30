import CNSAV.PressureDifferential
import CNSAV.PressureAffine
import CNSAV.PolynomialDegree

/-! Affine representatives of an actual H¹ pressure, with its weak gradient identified on each open triangle. -/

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
    {X : Whole ℝ} {G : Whole (Plane →L[ℝ] ℝ)}
namespace Mixed

/-- The local polynomial of a pressure and the actual cellwise weak
gradient, both with respect to the physical area measure. -/
structure LocalData (mesh : Triangulation Ω n h A) (q : Scalar Ω) (i : Fin n)
    (g : Plane) (a : ℝ) : Prop where
  /-- Affine pressure on the open triangle. -/
  formula : rep q =ᵐ[volume.restrict (interior (mesh.elem i).cell)] (fun z => ⟪g,z⟫+a)
  /-- Its gradient is almost everywhere constant. -/
  gradient : rep (gradQ Ω q) =ᵐ[volume.restrict (interior (mesh.elem i).cell)] (fun _ => g)

/-- Recover the two affine coefficients, using locality of weak
differentiation to identify the gradient with the linear coefficient. -/
theorem local_data (hq : AffineScalar mesh q) (i : Fin n) : ∃ g a, LocalData mesh q i g a := by
  obtain ⟨φ,hφ,he⟩ := hq.2 i
  obtain ⟨g,a,eq⟩ := hφ.affine
  refine ⟨g,a,he.trans (EventuallyEq.of_eq eq),?_⟩
  have h (j : Fin 2) : Partial Ω.region (axis j) (rep q)
      (fun z => rep (gradQ Ω q) z j) := by
    have hp : Partial Ω.region (axis j) (rep q) (rep (coord Ω j (gradQ Ω q))) :=
      (scalarGradient Ω false).spec hq.1 j
    exact hp.congr EventuallyEq.rfl (coord_rep _ _)
  have hd (j) := (h j).local_eq (coord_integrable _ _)
    isOpen_interior (mesh.inside i) hφ.smooth he
  filter_upwards [ae_all_iff.mpr hd] with x hx
  ext j
  rw [hx j,eq]
  have hf := (AffinePressure.covector g).hasFDerivAt (x := x) |>.add_const a
  change fderiv ℝ (fun z => AffinePressure.covector g z+a) x (axis j)=g j
  rw [hf.fderiv,AffinePressure.pairing]
  fin_cases j <;> simp [axis]

/-- On any fixed finite mesh the affine pressure gradient is essentially
bounded. The bound will be used solely for continuity of the representatives. -/
theorem slope_bound (hq : AffineScalar mesh q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂volume, ‖AffinePressure.slope q x‖ ≤ C := by
  choose g a hg using local_data hq
  let C := ∑ i, ‖g i‖
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h : ∀ᵐ x ∂area Ω, ‖rep (gradQ Ω q) x‖ ≤ C := by
    apply cells_ae mesh
    intro i
    filter_upwards [(hg i).gradient] with x hx
    rw [hx]
    exact Finset.single_le_sum (f := fun j => ‖g j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  refine ⟨C,hc,?_⟩
  filter_upwards [AffinePressure.slope_ae q,
    (ae_restrict_iff' Ω.isOpen.measurableSet).mp h] with x hx he
  rw [hx,AffinePressure.covector_norm]
  by_cases hv : x ∈ Ω.region
  · exact he hv
  simp [rep,hv,hc]

end Mixed

end CNSAV.Domain
