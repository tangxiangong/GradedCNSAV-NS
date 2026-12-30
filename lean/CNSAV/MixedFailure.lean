import CNSAV.MixedNodes
import CNSAV.EndpointAlgorithm

/-! The scalar deficit and interior velocity failure for the unpredicted method in mixed coordinates. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
open StartupLoss
variable {U U' : ℕ → l.space.mass} {S S' : ℕ → ℝ} {n : ℕ}
variable {L : ℕ → Level Ω A e} {grids : ℕ → Schedule T α G} {j : ℕ → ℕ}

/-- The comparison in full mixed coordinates. A single closed interval
and a positive error floor work on all sufficiently fine members of the
diagonal. Every solution has the given first-step loss, including the
unique physical multipliers at the unpredicted steps. -/
structure MixedFailure (L : ℕ → Level Ω A e) (grids : ℕ → Schedule T α G)
    (x : Velocity Ω) (f : ℝ → Velocity Ω) (j : ℕ → ℕ) : Prop where
  /-- The comparison uses the same spatial levels as the original solver. -/
  algorithm : ∀ n, (L (j n)).Algorithm T x
  /-- Existence of physical mixed solutions for the entire diagonal. -/
  computed : ∃ (U : ∀ n, ℕ → (L (j n)).space.mass) (S : ℕ → ℕ → ℝ),
    ∀ n, (L (j n)).UnpredictedScheme (grids n) x (U n) (S n)
  /-- Unique endpoints and recovery of each stream and pressure. -/
  unique : ∀ n U S, (L (j n)).UnpredictedScheme (grids n) x U S →
    (∀ V P, (L (j n)).UnpredictedScheme (grids n) x V P →
      ∀ i ≤ (grids n).N+2, U i=V i ∧ S i=P i) ∧
    (∀ i < (grids n).N+2, ∃! b : Scalar Ω × Scalar Ω,
      (L (j n)).UnpredictedStep (grids n) U S i b.1 b.2)
  /-- The first value tends to zero on the same sequence. -/
  first : ∀ (U : ∀ n, ℕ → (L (j n)).space.mass) (S : ℕ → ℕ → ℝ),
    (∀ n, (L (j n)).UnpredictedScheme (grids n) x (U n) (S n)) →
    Tendsto (fun n => S n 1) atTop (𝓝 0)
  /-- Every positive node, including both starts, has a small scalar. -/
  scalar : ∀ n U S, (L (j n)).UnpredictedScheme (grids n) x U S →
    ∀ i, 1 ≤ i → i ≤ (grids n).N+2 → |S i| ≤ Real.exp (-(1/T)*T)/2
  /-- Actual offending nodes in one fixed positive interval. -/
  velocity : ∃ s t δ : ℝ, 0 < s ∧ s < t ∧ t < T ∧ 0 < δ ∧
    ∀ᶠ n in atTop, ∀ U S, (L (j n)).UnpredictedScheme (grids n) x U S →
      ∃ i, 1 ≤ i ∧ i ≤ (grids n).N+2 ∧ (grids n).t i ∈ Icc s t ∧
        δ < ‖(U i : Velocity Ω)-f ((grids n).t i)‖

/-- Transfer the Schur deficit and the contradiction from the projected
momentum equation to all physical mixed solutions. Uniqueness lets the
interval and lower bound be chosen before any such solution. -/
theorem DeficitSequence.physical (h : DeficitSequence L grids x j)
    (alg : ∀ n, (L (j n)).Algorithm T x) (hf : Solution x T f) :
    MixedFailure L grids x f j := by
  obtain ⟨z⟩ := h.computed
  refine ⟨alg,⟨fun n => (z n).U,fun n => (z n).S,fun n => (z n).mixed⟩,?_,?_,?_,?_⟩
  · intro n U S a
    exact ⟨fun _ _ v _ hi => a.unique v hi,fun _ hi => a.multipliers (alg n).stable hi⟩
  · intro U S a
    exact h.first (fun n => (a n).run)
  · intro n U S a i lo hi
    exact (a.run.scalar_le_max lo hi).trans (h.maximum n a.run).2
  · obtain ⟨s,t,hs,hst,ht,⟨δ,hd,bad⟩,_⟩ := h.velocity z f hf
    refine ⟨s,t,δ,hs,hst,ht,hd,?_⟩
    filter_upwards [bad] with n hn U S a
    obtain ⟨i,lo,hi,mem,hv⟩ := (z n).large_node hd hn
    refine ⟨i,lo,hi,mem,?_⟩
    rw [(a.unique (z n).mixed hi).1]
    exact hv

end CNSAV.Domain
