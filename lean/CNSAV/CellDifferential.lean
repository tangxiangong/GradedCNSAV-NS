import CNSAV.WeakSum
import CNSAV.PolynomialPieces

/-! The broken derivative is the unique L²-valued interior derivative on the mesh. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {E : Type*} [NormedAddCommGroup E] {v : Mass Ω E} {u : Fin n → Plane → E}
variable [NormedSpace ℝ E] [CompleteSpace E]
    {w : Mass Ω E} {g d : Mass Ω (Plane →L[ℝ] E)}

/-- Differentiation on open elements only, allowing jumps in the traces. -/
def CellDerivative (mesh : Triangulation Ω n h A) (v : Mass Ω E)
    (g : Mass Ω (Plane →L[ℝ] E)) :=
  ∀ i, WeakDerivative (interior (mesh.elem i).cell) (rep v) (rep g)

omit [CompleteSpace E] in
/-- Representatives preserve real linear combinations almost everywhere. -/
theorem rep_linear (v w : Mass Ω E) (c : ℝ) :
    rep (v+c • w) =ᵐ[volume] rep v+c • rep w :=
  (rep_add _ _).trans (EventuallyEq.rfl.add (rep_smul _ _))

/-- The local distributional derivatives form a single linear
graph, since the element interiors cover the mass space up to null sets. -/
theorem cell_graph (mesh : Triangulation Ω n h A) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] : Graph (CellDerivative (E := E) mesh) := by
  constructor
  · intro i
    exact (weak_zero _).congr (ae_restrict_of_ae rep_zero.symm) (ae_restrict_of_ae rep_zero.symm)
  · intro x y f g hx hy c i
    exact ((hx i).combine (hy i) (rep_integrable x) (rep_integrable f)
      (rep_integrable y) (rep_integrable g) c).congr
        (ae_restrict_of_ae (rep_linear _ _ _).symm)
        (ae_restrict_of_ae (rep_linear _ _ _).symm)
  · intro x f g hf hg
    exact rep_ext (cells_ae mesh fun i => (hf i).unique (hg i) isOpen_interior
      (rep_integrable f) (rep_integrable g))

/-- The broken differential, used only on the domain of its graph. -/
noncomputable def differential (mesh : Triangulation Ω n h A) :=
  (cell_graph mesh E).map

/-- Canonical representative of the derivative of a broken H¹ field. -/
theorem CellDerivative.value (a : CellDerivative mesh v g) :
    differential mesh v=g := (cell_graph mesh E).eval a

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Strong measurability of the chosen extended representative. -/
theorem rep_measurable (v : Mass Ω E) : StronglyMeasurable (rep v) :=
  (Lp.stronglyMeasurable v).indicator Ω.isOpen.measurableSet

omit [CompleteSpace E] in
/-- The cut pieces of any broken H¹ field, with exact sums of
the squared mass and the squared derivative norm. -/
theorem CellDerivative.pieces [MeasurableSpace E] [BorelSpace E] (a : CellDerivative mesh v g) :
    ∃ b : Pieces mesh E, FEM.assemble b.value =ᵐ[volume] rep v ∧
      b.mass=‖v‖^2 ∧ b.energy=‖g‖^2 := by
  let cut (i : Fin n) := interior (mesh.elem i).cell
  let b : Pieces mesh E := ⟨fun i => (cut i).indicator (rep v),
    fun i => (cut i).indicator (rep g),fun i =>
      cut_piece (rep_measurable v).measurable (rep_measurable g)
        (cell_integrable _ mesh i) (cell_integrable _ mesh i) (a i)⟩
  refine ⟨b,cut_assembly (mesh := mesh) (u := fun _ => rep v) (fun _ => EventuallyEq.rfl),?_,?_⟩
  · change (∑ i, massSq ((interior (mesh.elem i).cell).indicator (rep v)))=_
    simp_rw [cut_mass]
    exact cell_masses (u := fun _ => rep v) (mesh := mesh) (fun _ => EventuallyEq.rfl)
  · change (∑ i, massSq ((interior (mesh.elem i).cell).indicator (rep g)))=_
    simp_rw [cut_mass]
    exact cell_masses (u := fun _ => rep g) (mesh := mesh) (fun _ => EventuallyEq.rfl)

end CNSAV.Domain
