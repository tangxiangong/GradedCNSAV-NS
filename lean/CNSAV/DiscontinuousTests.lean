import CNSAV.PieceDerivative

/-! Realization of all discontinuous scalar affine tests and their volume pairings. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {p : Scalar Ω} {f : Plane → Plane} {φ : Plane → ℝ} {T : Triangle}
    {a : Fin n → Plane} {c : Fin n → ℝ}
    {Y : Fin n → Plane → Plane} {Q : (Fin n → Plane) → (Fin n → ℝ) → Scalar Ω}

/-- Lift arbitrary local square-integrable data to the mass space
by assigning the skeleton measure zero. No interelement continuity
is required. -/
theorem glue_mass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Fin n → Plane → E}
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict (interior (mesh.elem i).cell))) :
    ∃ v : Mass Ω E, ∀ i, rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] f i := by
  let y (i) := (interior (mesh.elem i).cell).indicator (f i)
  have hm : MemLp (FEM.assemble y) 2 (area Ω) := by
    apply MemLp.mono_measure (Measure.restrict_le_self (μ := volume) (s := Ω.region))
    exact memLp_finset_sum (f := y) Finset.univ fun i _ =>
      (memLp_indicator_iff_restrict isOpen_interior.measurableSet).mpr (hf i)
  let v := hm.toLp (FEM.assemble y)
  refine ⟨v,fun i => ?_⟩
  have h : rep v =ᵐ[area Ω] FEM.assemble y := (rep_ae v).trans hm.coeFn_toLp
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (mesh.inside i) h,
    ae_restrict_mem isOpen_interior.measurableSet] with x hx hi
  exact hx.trans ((assemble_inside (u := y) (fun _ _ hn => indicator_of_notMem hn _) i hi).trans
    (indicator_of_mem hi _))

/-- All choices of independent affine coefficients give actual
square-integrable pressure tests on the polygon. -/
theorem discontinuous_tests (mesh : Triangulation Ω n h A) :
    ∃ Q, Discontinuous mesh (coords Ω) Q := by
  have h (a : Fin n → Plane) (c : Fin n → ℝ) (i : Fin n) :
      MemLp (fun x => ⟪a i,x⟫+c i) 2 (volume.restrict (interior (mesh.elem i).cell)) :=
    compact_mass (mesh.elem i).compact ((continuous_const.inner continuous_id).add continuous_const)
  choose Q hQ using fun a c => glue_mass (mesh := mesh) (h a c)
  exact ⟨Q,hQ⟩

/-- Two mass vectors with the same values on each open cell are equal. -/
theorem cell_ext {E : Type*} [NormedAddCommGroup E] {u v : Mass Ω E}
    (h : ∀ i, rep u =ᵐ[volume.restrict (interior (mesh.elem i).cell)] rep v) : u=v :=
  rep_ext (cells_ae mesh h)

/-- Pair a mass field with the discontinuous scalar test by a sum
over the physical open elements, without averaging shared vertices. -/
theorem discontinuous_pair (hq : Discontinuous mesh (coords Ω) Q) (p : Scalar Ω)
    (a : Fin n → Plane) (c : Fin n → ℝ) :
    ⟪p,Q a c⟫=∑ i, ∫ x in interior (mesh.elem i).cell, rep p x*(⟪a i,x⟫+c i) := by
  have hi : IntegrableOn (fun z => ⟪p z,Q a c z⟫) Ω.region :=
    L2.integrable_inner (𝕜 := ℝ) _ _
  rw [L2.inner_def]
  change (∫ z in Ω.region, ⟪p z,Q a c z⟫)=_
  rw [setIntegral_congr_set (open_cells mesh).symm,
    integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet) mesh.disjoint
      (fun i => hi.mono_set (mesh.inside i))]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  have he : rep (Q a c) =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
      (fun z => ⟪a i,z⟫+c i) := hq _ _ _
  filter_upwards [cell_rep mesh p i,(cell_rep mesh (Q a c) i).symm.trans he] with z hz ht
  simp [hz,ht,mul_comm]

end CNSAV.Domain
