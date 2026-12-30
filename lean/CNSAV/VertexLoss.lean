import CNSAV.TriangleDomain
import CNSAV.MassSpace

/-! The sum of three squared vertex contributions and its integral on a single physical triangle. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {n : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {E : Type*} [NormedAddCommGroup E]
    {d : Plane → E} {q : Plane → Plane → E} {x y : Plane}
namespace Vertex

/-- Sum of the squared magnitudes of a field at the physical vertices. -/
noncomputable def loss (T : Triangle) (d : Plane → E) :=
  ‖d (T.map 0)‖^2+‖d (T.map (axis 0))‖^2+‖d (T.map (axis 1))‖^2

/-- The vertex sum is nonnegative. -/
theorem loss_nonneg (T : Triangle) (d : Plane → E) : 0 ≤ loss T d := by
  unfold loss
  positivity

/-- Each vertex value is controlled by the square root of the sum. -/
theorem value (T : Triangle) (d : Plane → E) (hx : x ∈ vertices) :
    ‖d (T.map x)‖ ≤ Real.sqrt (loss T d) := by
  apply Real.le_sqrt_of_sq_le
  change x ∈ ({0,axis 0,axis 1} : Set Plane) at hx
  have h₀ := sq_nonneg ‖d (T.map 0)‖
  have h₁ := sq_nonneg ‖d (T.map (axis 0))‖
  have h₂ := sq_nonneg ‖d (T.map (axis 1))‖
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl <;> unfold loss <;> linarith only [h₀,h₁,h₂]

/-- No multiplicity from other cells occurs when integrating the
three vertex contributions on one open element. -/
theorem integral_loss (ha : ∀ z ∈ T.map '' vertices,
    Integrable (fun x => ‖q x z‖^2) (area T.domain) ∧
      (∫ x, ‖q x z‖^2 ∂area T.domain) ≤ C) :
    Integrable (fun x => loss T (q x)) (area T.domain) ∧
      (∫ x, loss T (q x) ∂area T.domain) ≤ 3*C := by
  obtain ⟨i₀,h₀⟩ := ha _ ⟨0,by simp [vertices],rfl⟩
  obtain ⟨i₁,h₁⟩ := ha _ ⟨axis 0,by simp [vertices,axis],rfl⟩
  obtain ⟨i₂,h₂⟩ := ha _ ⟨axis 1,by simp [vertices,axis],rfl⟩
  refine ⟨(i₀.add i₁).add i₂,?_⟩
  unfold loss
  have i : Integrable (fun x => ‖q x (T.map 0)‖^2+‖q x (T.map (axis 0))‖^2)
      (area T.domain) := i₀.add i₁
  rw [integral_add i i₂,integral_add i₀ i₁]
  linarith only [h₀,h₁,h₂]

end Vertex

end CNSAV.Domain
