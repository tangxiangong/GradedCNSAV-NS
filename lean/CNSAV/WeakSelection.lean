import CNSAV.MassProjection
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Compact

/-! Simultaneous weak selection on a common ultrafilter, using Banach–Alaoglu and the real Hilbert representation. -/

namespace CNSAV.Domain
open Spatial Filter Set Metric
open scoped RealInnerProductSpace ENNReal ContDiff Topology

namespace GalerkinLimit
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {K P : W →L[ℝ] W} {D : ℕ → W →L[ℝ] W} {F : Ultrafilter ℕ}
    {x y : W} {X Y : ℕ → W} {s t a C M : ℝ}

/-- One fixed ultrafilter refining the natural order. All physical
times and all derivatives use this same filter. -/
noncomputable def along := Ultrafilter.of (atTop : Filter ℕ)

/-- Ordinary convergence along spatial refinement implies convergence
along the selected filter. -/
theorem along_le : (along : Filter ℕ) ≤ atTop := Ultrafilter.of_le _

/-- Compactness supplies a limit without choosing a different sequence
of meshes for each time. -/
theorem select_compact {E : Type*} [TopologicalSpace E] {S : Set E} {f : ℕ → E}
    (F : Ultrafilter ℕ) (hs : IsCompact S) (hf : ∀ n, f n ∈ S) :
    ∃ z ∈ S, Tendsto f (F : Filter ℕ) (𝓝 z) := by
  obtain ⟨z,hz,he⟩ := hs.ultrafilter_le_nhds' (F.map f) (by
    change S ∈ ((F.map f : Ultrafilter E) : Filter E)
    rw [Ultrafilter.coe_map]
    change f ⁻¹' S ∈ (F : Filter ℕ)
    exact mem_of_superset univ_mem fun n _ => hf n)
  rw [Ultrafilter.coe_map] at he
  exact ⟨z,hz,he⟩

/-- Weak limit with preservation of a uniform mass bound. -/
theorem weak_limit (F : Ultrafilter ℕ) (h : ∀ n, ‖X n‖ ≤ M) :
    ∃ z : W, ‖z‖ ≤ M ∧ ∀ y, Tendsto (fun n => ⟪X n,y⟫) (F : Filter ℕ) (𝓝 ⟪z,y⟫) := by
  let d := InnerProductSpace.toDual ℝ W
  let f (n) : WeakDual ℝ W := StrongDual.toWeakDual (d (X n))
  obtain ⟨q,hq,ht⟩ := select_compact (f := f) F
    (WeakDual.isCompact_closedBall ℝ (0 : StrongDual ℝ W) M) (by
      intro n
      change d (X n) ∈ closedBall (0 : StrongDual ℝ W) M
      rw [mem_closedBall,dist_zero_right,d.norm_map]
      exact h n)
  refine ⟨d.symm (WeakDual.toStrongDual q),?_,?_⟩
  · rw [d.symm.norm_map]
    simpa only [mem_preimage,mem_closedBall,dist_zero_right] using hq
  intro y
  rw [show ⟪d.symm (WeakDual.toStrongDual q),y⟫=(WeakDual.toStrongDual q) y from
    InnerProductSpace.toDual_symm_apply]
  exact tendsto_iff_forall_eval_tendsto_topDualPairing.mp ht y

end GalerkinLimit

end CNSAV.Domain
