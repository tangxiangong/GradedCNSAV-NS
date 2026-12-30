import CNSAV.CellDifferential

/-! Identification of the broken differential from zero-extended pieces. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {E : Type*} [NormedAddCommGroup E] {v : Mass Ω E} {u : Fin n → Plane → E}
variable [NormedSpace ℝ E] [MeasurableSpace E] {b : Pieces mesh E}

omit [NormedSpace ℝ E] [MeasurableSpace E] in
/-- The element sum equals the unique active summand at every
point of an open triangle. -/
theorem assemble_inside (h : ∀ i, ∀ x ∉ interior (mesh.elem i).cell, u i x=0)
    (j : Fin n) {x : Plane} (hx : x ∈ interior (mesh.elem j).cell) :
    FEM.assemble u x=u j x := by
  rw [FEM.assemble,Finset.sum_eq_single j]
  · exact fun i _ hi => h i x (fun hu => disjoint_left.mp (mesh.disjoint hi) hu hx)
  · simp

/-- A piecewise weak derivative is a mass field on the domain.
Its squared norm is exactly the sum of all the local energies. -/
theorem derivative_from_pieces (he : FEM.assemble b.value =ᵐ[volume] rep v) :
    ∃ g, CellDerivative mesh v g ∧ ‖g‖^2=b.energy := by
  have hu (i) := (b.localH1 i).physical
  have hm : MemLp (FEM.assemble b.gradient) 2 (area Ω) := by
    apply MemLp.mono_measure (Measure.restrict_le_self (μ := volume) (s := Ω.region))
    exact memLp_finset_sum (f := b.gradient) Finset.univ fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hu i).derivative).mpr (hu i).energy
  let g := hm.toLp (FEM.assemble b.gradient)
  have hg (i) : b.gradient i =ᵐ[volume.restrict (interior (mesh.elem i).cell)] rep g := by
    have ha : rep g =ᵐ[area Ω] FEM.assemble b.gradient := (rep_ae g).trans hm.coeFn_toLp
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (mesh.inside i) ha,
      ae_restrict_mem isOpen_interior.measurableSet] with x hh hx
    exact ((assemble_inside (fun j => (hu j).gradient) i hx).symm.trans hh.symm)
  refine ⟨g,fun i => (hu i).weak.congr ?_ (hg i),?_⟩
  · filter_upwards [ae_restrict_of_ae he,ae_restrict_mem isOpen_interior.measurableSet] with x hh hx
    exact ((assemble_inside (fun j => (hu j).field) i hx).symm.trans hh)
  · rw [← cell_masses hg]
    apply Finset.sum_congr rfl
    intro i _
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [(hu i).gradient x hx,norm_zero]; norm_num

variable [CompleteSpace E]

/-- Exact identification of the energy of the broken differential
with a supplied admissible set of pieces. -/
theorem differential_energy (he : FEM.assemble b.value =ᵐ[volume] rep v) :
    CellDerivative mesh v (differential mesh v) ∧ ‖differential mesh v‖^2=b.energy := by
  obtain ⟨g,hg,he⟩ := derivative_from_pieces he
  rw [hg.value]
  exact ⟨hg,he⟩

end CNSAV.Domain
