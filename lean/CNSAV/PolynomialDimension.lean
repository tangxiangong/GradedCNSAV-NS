import CNSAV.Elements
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! Finite-dimensionality of piecewise polynomial spaces in L².
Use germs for a.e. equality, so that no selection of point values on
edges is needed. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff

variable {Ω : Polygon} {n k l : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {f g : Plane → ℝ} {u v : Plane → Plane}

/-- Linear parametrization of affine functions in the plane. -/
noncomputable def affineForm : (ℝ × (Plane →ₗ[ℝ] ℝ)) →ₗ[ℝ] (Plane → ℝ) where
  toFun z x := z.1+z.2 x
  map_add' a b := by ext; simp; ring
  map_smul' c a := by ext; simp [mul_add]

/-- Every scalar polynomial of total degree at most k lies in
the kth power of the space of affine functions. -/
theorem Polynomial.coefficients (p : Polynomial k f) : f ∈ (LinearMap.range affineForm)^k := by
  have h : 1 ≤ LinearMap.range affineForm := by
    apply Submodule.one_le.mpr
    exact ⟨(1,0),by ext; simp [affineForm]⟩
  induction p with
  | constant c =>
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨c,rfl⟩
  | linear L =>
    rw [pow_one]
    exact ⟨(0,L.toLinearMap),by ext; simp [affineForm]⟩
  | add _ _ a b => exact Submodule.add_mem _ a b
  | mul _ _ a b =>
    rw [pow_add]
    exact Submodule.mul_mem_mul a b
  | mono _ h' a => exact (pow_le_pow_right₀ h h') a

/-- Passage from functions to equality classes on a given element. -/
noncomputable def Triangle.germ (T : Triangle) :
    (Plane → ℝ) →ₗ[ℝ] Germ (ae (volume.restrict (interior T.cell))) ℝ where
  toFun f := f
  map_add' := Germ.coe_add
  map_smul' := Germ.coe_smul

/-- Local coefficient space as a subspace of a.e. classes. -/
noncomputable def Triangle.coefficients (T : Triangle) (k : ℕ) :=
  ((LinearMap.range affineForm)^k).map T.germ

/-- The polynomial coefficient space is finite by finite generation
of products of submodules, followed by a linear image. -/
theorem Triangle.finite_coefficients (T : Triangle) (k : ℕ) :
    FiniteDimensional ℝ (T.coefficients k) := by
  have h : (LinearMap.range affineForm).FG := Module.Finite.iff_fg.mp inferInstance
  exact Module.Finite.iff_fg.mpr ((h.pow k).map _)

/-- Membership of the almost-everywhere class of a local polynomial. -/
theorem LocalPoly.germ (p : LocalPoly T k f) : T.germ f ∈ T.coefficients k := by
  obtain ⟨g,hg,he⟩ := p
  exact ⟨g,hg.coefficients,Germ.coe_eq.mpr he.symm⟩

/-- Vanishing on every open cell implies vanishing a.e. in the
domain. All boundaries are removed in one finite union. -/
theorem Triangulation.ae_inside (mesh : Triangulation Ω n h A) :
    ∀ᵐ x ∂volume.restrict Ω.region, ∃ i, x ∈ interior (mesh.elem i).cell := by
  have h : ∀ᵐ x ∂volume, ∀ i, x ∉ frontier (mesh.elem i).cell :=
    ae_all_iff.mpr (fun i => (show ∀ᵐ x ∂volume, x ∉ frontier (mesh.elem i).cell from
      ae_iff.mpr (by simpa using (mesh.elem i).frontier_null)))
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hu
  have he : x ∈ ⋃ i, (mesh.elem i).cell := mesh.cover.symm ▸ subset_closure hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp he
  exact ⟨i,by by_contra hh; exact hx i ⟨subset_closure hi,hh⟩⟩

/-- Equality of the elementwise germs gives equality almost
everywhere on the physical domain. -/
theorem Triangulation.germ_ext (mesh : Triangulation Ω n h A)
    (he : ∀ i, (mesh.elem i).germ f=(mesh.elem i).germ g) :
    f =ᵐ[volume.restrict Ω.region] g := by
  have hall : ∀ᵐ x ∂volume, ∀ i, x ∈ interior (mesh.elem i).cell → f x=g x :=
    ae_all_iff.mpr (fun i => (ae_restrict_iff' isOpen_interior.measurableSet).mp
      (Germ.coe_eq.mp (he i)))
  filter_upwards [ae_restrict_of_ae hall,mesh.ae_inside] with x hx hi
  obtain ⟨i,hi⟩ := hi
  exact hx i hi

end CNSAV.FEM
