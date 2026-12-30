import CNSAV.DirichletGraph
import Mathlib.Analysis.Normed.Operator.Banach

/-! Closed graph estimates for the true weak gradient of every value of a continuous mass operator, for both scalar and vector fields. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
variable {p q : Scalar Ω} {G : MatrixField Ω}
namespace Stationary
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Qualitative scalar regularity yields a continuous operator with
the prescribed weak scalar gradient. -/
theorem scalar_operator (K : H →L[ℝ] Scalar Ω) (h : ∀ x, K x ∈ scalarFirst Ω false) :
    ∃ D : H →L[ℝ] Velocity Ω, ∀ x, D x=gradQ Ω (K x) := by
  let G := (gradQ Ω).comp K.toLinearMap
  have hc : Continuous G := by
    apply LinearMap.continuous_of_seq_closed_graph
    intro u x y hx hy
    have hg : ScalarGrad false (K x) y := ScalarGrad.limit
      (fun n => (scalarGradient Ω false).spec (h (u n))) ((K.continuous.tendsto _).comp hx) hy
    exact ((scalarGradient Ω false).eval hg).symm
  exact ⟨⟨G,hc⟩,fun _ => rfl⟩

/-- The same argument for vector fields, with all four derivative
identities passed to the limit separately. -/
theorem vector_operator (K : H →L[ℝ] Velocity Ω) (h : ∀ x, K x ∈ first Ω) :
    ∃ D : H →L[ℝ] MatrixField Ω, ∀ x, D x=grad Ω (K x) := by
  let G := (grad Ω).comp K.toLinearMap
  have hc : Continuous G := by
    apply LinearMap.continuous_of_seq_closed_graph
    intro u x y hx hy
    have hg : Grad false (K x) y :=
      fun i j => Diff.limit (fun n => grad_spec (h (u n)) i j)
        (coord_limit i ((K.continuous.tendsto _).comp hx)) (coord_limit (i,j) hy)
    exact ((vectorGradient Ω false).eval hg).symm
  exact ⟨⟨G,hc⟩,fun _ => rfl⟩

/-- Each second column gradient is a bounded operator once the
velocity is known to have both weak derivatives. -/
theorem second_operator (K : H →L[ℝ] Velocity Ω) (h : ∀ x, K x ∈ strong Ω) (j : Fin 2) :
    ∃ B : H →L[ℝ] MatrixField Ω, ∀ x, B x=grad Ω (derivative Ω j (K x)) := by
  obtain ⟨D,hd⟩ := vector_operator K (fun x => dir_first _ (h x).1)
  let L := ((columnMap j).compLpL 2 (area Ω)).comp D
  have he (x) : L x=derivative Ω j (K x) := by
    dsimp only [L,ContinuousLinearMap.comp_apply]
    rw [hd]
    rfl
  obtain ⟨B,hb⟩ := vector_operator L (fun x => (he x).symm ▸ strong_derivative (h x) j)
  exact ⟨B,fun x => by rw [hb,he]⟩

end Stationary

end CNSAV.Domain
