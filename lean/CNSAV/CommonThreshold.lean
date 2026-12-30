import CNSAV.RefiningTime
import CNSAV.PhysicalRates

/-! One positive step threshold for the entire family of graded meshes at fixed physical data. -/

namespace CNSAV.Paper
open Partition Spatial FEM Set
variable {N : ℕ} {t : ℕ → ℝ} {τ α G D T r d : ℝ}

/-- Widening a comparison constant leaves the nodes, the first
power law and the actual maximum step unchanged. -/
theorem Partition.enlarge (p : Partition N t τ α G T) (h : G ≤ D) :
    Partition N t τ α D T := by
  refine ⟨p.regular,p.zero,p.final,p.inc,p.lo,p.hi,p.one.trans h,p.maxStep,p.first,?_,?_⟩
  · intro i hi hi'
    have ht := p.grading.time_pos hi hi'.le
    have hp := p.final_pos
    have hk := p.grading.tau_pos
    exact (p.upper i hi hi').trans (by gcongr)
  · intro i hi hi'
    exact (p.lower i hi hi').trans (mul_le_mul_of_nonneg_right h (sub_pos.mpr (p.inc i hi')).le)

/-- A schedule from precisely the primitive mesh conditions, with
the paper's N represented by N+2. The maximum is computed, not supplied. -/
def Schedule.ofNodes (N : ℕ) (t : ℕ → ℝ) (hN : 0 < N)
    (zero : t 0=0) (final : t (N+2)=T) (inc : ∀ i < N+2, t i < t (i+1))
    (lo : (3:ℝ)/4 < α) (hi : α < 1) (one : 1 ≤ G)
    (first : t 1=(meshStep N t)^(1/(1-α)))
    (upper : ∀ i, 1 ≤ i → i < N+2 → t (i+1)-t i ≤ G*(t i/T)^α*meshStep N t)
    (lower : ∀ i, 1 ≤ i → i < N+2 → (t i/T)^α*meshStep N t ≤ G*(t (i+1)-t i)) :
    Schedule T α G :=
  ⟨N,t,partition_of_mesh N t hN zero final inc lo hi one first upper lower⟩

/-- One actual admissible partition fixes the rates for every other
member, even if the normalizing parameter only bounds its maximum.
Enlarging G to max G 2 supplies that partition even when the
input collection has not been enumerated. -/
theorem common_choice {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ht : 0 < T) (lo : (3:ℝ)/4 < α) (hi : α < 1) (G : ℝ) (hd : 0 < d)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) (X : Fields W) (P : W →L[ℝ] W)
    (tests : Submodule ℝ W) (A b : ℝ) (x : W) :
    ∃ c : TimeChoice, ∀ {N t τ} (p : Partition N t τ α G T),
      rateChoice (p.enlarge (le_max_left G 2)) hd hr X P tests A b x=c := by
  obtain ⟨s,_⟩ := Schedule.refining ht lo hi
  let p := (s 0).grid.enlarge (le_max_right G 2)
  exact ⟨rateChoice p hd hr X P tests A b x,fun q =>
    rateChoice_eq (q.enlarge (le_max_left G 2)) p hd hr X P tests A b x⟩

end CNSAV.Paper
