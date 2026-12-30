import CNSAV.CellMeasure
import CNSAV.MassSpace

/-! Mass and support of the assembly of actual local representatives. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {E : Type*} [NormedAddCommGroup E] {v : Mass Ω E} {u : Fin n → Plane → E}

/-- Squared mass of the chosen representative in the polygon. -/
theorem mass_square (v : Mass Ω E) : ‖v‖^2=∫ z in Ω.region, ‖v z‖^2 := by
  simpa using l2_square (Lp.memLp v)

/-- The union of the open elements agrees with the polygon up
to the finite union of edges. -/
theorem open_cells (mesh : Triangulation Ω n h A) :
    (⋃ i, interior (mesh.elem i).cell) =ᵐ[volume] Ω.region := by
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp mesh.ae_inside] with z hz
  exact propext ⟨fun hu => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    exact mesh.inside i hi,fun h => mem_iUnion.mpr (hz h)⟩

/-- A property true almost everywhere on each open cell holds
almost everywhere in the physical mass measure. -/
theorem cells_ae (mesh : Triangulation Ω n h A) {P : Plane → Prop}
    (h : ∀ i, ∀ᵐ z ∂volume.restrict (interior (mesh.elem i).cell), P z) :
    ∀ᵐ z ∂area Ω, P z := by
  have ht := ae_all_iff.mpr fun i => (ae_restrict_iff' isOpen_interior.measurableSet).mp (h i)
  filter_upwards [ae_restrict_of_ae ht,mesh.ae_inside] with z hz hi
  obtain ⟨i,hi⟩ := hi
  exact hz i hi

/-- The representative of a mass class on one open element. -/
theorem cell_rep (mesh : Triangulation Ω n h A) (v : Mass Ω E) (i : Fin n) :
    rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] v :=
  ae_restrict_of_ae_restrict_of_subset (mesh.inside i) (rep_ae v)

/-- Sum the cellwise squared masses without a mesh cardinality
factor. Values on the skeleton do not enter the integral. -/
theorem cell_masses (he : ∀ i, u i =ᵐ[volume.restrict (interior (mesh.elem i).cell)] rep v) :
    (∑ i, ∫ z in interior (mesh.elem i).cell, ‖u i z‖^2)=‖v‖^2 := by
  have hi : IntegrableOn (fun z => ‖v z‖^2) Ω.region := mass_integrable (Lp.memLp v)
  rw [mass_square,setIntegral_congr_set (open_cells mesh).symm,
    integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet) mesh.disjoint
      (fun i => hi.mono_set (mesh.inside i))]
  exact Finset.sum_congr rfl fun i _ => integral_congr_ae
    (((he i).trans (cell_rep mesh v i)).mono fun _ h => congrArg (fun x => ‖x‖^2) h)

/-- Each local mass is bounded by the global mass. -/
theorem cell_mass_le {f : Plane → E} {i : Fin n}
    (he : f =ᵐ[volume.restrict (interior (mesh.elem i).cell)] rep v) :
    (∫ z in interior (mesh.elem i).cell, ‖f z‖^2) ≤ ‖v‖^2 := by
  have hi : IntegrableOn (fun z => ‖v z‖^2) Ω.region := mass_integrable (Lp.memLp v)
  rw [mass_square,integral_congr_ae ((he.trans (cell_rep mesh v i)).mono
    fun z h => congrArg (fun x => ‖x‖^2) h)]
  exact setIntegral_mono_set hi (Eventually.of_forall (fun _ => sq_nonneg _))
    (Eventually.of_forall fun _ hx => mesh.inside i hx)

/-- Cutting a function to one open cell gives precisely its
local squared mass in the whole-plane convention. -/
theorem cut_mass (T : Triangle) (f : Plane → E) :
    massSq ((interior T.cell).indicator f)=∫ z in interior T.cell, ‖f z‖^2 := by
  rw [massSq,← integral_indicator isOpen_interior.measurableSet]
  congr 1
  ext z
  by_cases hz : z ∈ interior T.cell <;> simp [hz]

/-- Assemble the local fields on the plane by summing the disjoint
zero extensions. The result equals the global zero extension a.e. -/
theorem cut_assembly (he : ∀ i, u i =ᵐ[volume.restrict (interior (mesh.elem i).cell)] rep v) :
    FEM.assemble (fun i => (interior (mesh.elem i).cell).indicator (u i)) =ᵐ[volume]
      rep v := by
  have ht := ae_all_iff.mpr fun i => (ae_restrict_iff' isOpen_interior.measurableSet).mp (he i)
  filter_upwards [ht,(ae_restrict_iff' Ω.isOpen.measurableSet).mp mesh.ae_inside] with z hz hi
  rw [FEM.assemble]
  by_cases hu : z ∈ Ω.region
  · obtain ⟨i,hi⟩ := hi hu
    rw [Finset.sum_eq_single i,indicator_of_mem hi,hz i hi]
    · intro j _ hj
      exact indicator_of_notMem (fun hx => disjoint_left.mp (mesh.disjoint hj) hx hi) _
    · simp
  · rw [rep,indicator_of_notMem hu]
    exact Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hx => hu (mesh.inside i hx)) _

end CNSAV.Domain
