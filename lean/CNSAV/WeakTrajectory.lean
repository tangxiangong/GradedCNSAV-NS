import CNSAV.DualDistribution
import CNSAV.TestMomentum
import CNSAV.ProjectedEquation

/-! Continuous weak solutions with time derivative in the strong dual of the solenoidal homogeneous test space. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
namespace Energy

/-- The test space is dense in the full solenoidal mass space. -/
theorem dense (hx : x ∈ free Ω) : x ∈ closure (Set.range (mass Ω)) := by
  obtain ⟨u,hu,he⟩ := domain_dense hx
  exact mem_closure_iff_seq_limit.mpr
    ⟨u,fun n => represent ⟨(hu n).1.1,(hu n).2⟩,he⟩

/-- Two test-space vectors with the same velocity have the same weak gradient. -/
theorem mass_injective (Ω : Polygon) : Function.Injective (mass Ω) := by
  intro v w h
  exact Subtype.ext (by rw [← gradient v,← gradient w,h])

/-- Closure of the embedded no-slip tests is exactly the mass
space specified by distributional divergence and zero normal trace. -/
theorem closure_mass (Ω : Polygon) :
    closure (Set.range (mass Ω))=(free Ω : Set (Velocity Ω)) := by
  refine Subset.antisymm (closure_minimal ?_ (gradients Ω).isClosed_orthogonal)
    (fun _ h => dense h)
  rintro _ ⟨v,rfl⟩
  exact (member v).2

end Energy

/-- Weak formulation at the regularity of the introduction. There is
no energy inequality, pressure or positive-time regularity in this definition. -/
def WeakSolution (x : Velocity Ω) (T : ℝ) (f : ℝ → Velocity Ω) : Prop :=
  f 0=x ∧ (∀ t ∈ Icc 0 T, f t ∈ free Ω) ∧
    ∃ V D, Energy.TestedPath (Energy.mass Ω) T f V D ∧ Energy.Individual T V D

/-- Distributional and primitive formulations coincide, including
the initial mass trace and the null set of the momentum balance. -/
theorem weak_iff_path (a : Gagliardo Ω (1/2) C) : WeakSolution x T f ↔
    f 0=x ∧ ∃ V D, Energy.Path (Energy.mass Ω) T f V D ∧ Energy.Momentum T V D := by
  constructor
  · rintro ⟨hf,hs,V,D,p,h⟩
    refine ⟨hf,V,D,Energy.path_iff.mpr ⟨?_,p⟩,(Energy.momentum_iff a).mpr h⟩
    intro t hu
    rw [Energy.closure_mass]
    exact hs t hu
  · rintro ⟨hf,V,D,p,h⟩
    obtain ⟨hs,hp⟩ := Energy.path_iff.mp p
    rw [Energy.closure_mass] at hs
    exact ⟨hf,hs,V,D,hp,(Energy.momentum_iff a).mp h⟩

end CNSAV.Domain
