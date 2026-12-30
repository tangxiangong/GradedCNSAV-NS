import CNSAV.Lattice

/-! Convex averages in overlapping lattice strips and transfer to their common face. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
namespace Tile
variable {u v : Tile m} {l : Fin 3}

variable {ι : Type*} {S : Finset ι} {w f : ι → ℝ}

/-- If a convex average in one strip lies in another unit lattice
strip, every positively weighted point also lies in the second.
Only integrality of the endpoints is used. -/
theorem strip_transfer {a b : ℕ} (hw : ∀ i ∈ S, 0 ≤ w i) (he : ∑ i ∈ S, w i=1)
    (hf : ∀ i ∈ S, f i ∈ Icc (a:ℝ) (a+1))
    (hg : (∑ i ∈ S, w i*f i) ∈ Icc (b:ℝ) (b+1))
    {j : ι} (hj : j ∈ S) (hp : 0 < w j) : f j ∈ Icc (b:ℝ) (b+1) := by
  constructor
  · rcases le_or_gt b a with h|h
    · exact (show (b:ℝ) ≤ a by exact_mod_cast h).trans (hf j hj).1
    have h' : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b from h)
    by_contra! ht
    have hi : (∑ i ∈ S, w i*f i)<∑ i ∈ S, w i*b :=
      Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left
        ((hf i hi).2.trans h') (hw i hi)) ⟨j,hj,mul_lt_mul_of_pos_left ht hp⟩
    rw [← Finset.sum_mul,he,one_mul] at hi
    exact hg.1.not_gt hi
  · rcases le_or_gt a b with h|h
    · exact (hf j hj).2.trans (by gcongr)
    have h' : (b:ℝ)+1 ≤ a := by exact_mod_cast (show b+1 ≤ a from h)
    by_contra! ht
    have hi : (∑ i ∈ S, w i*(b+1))<∑ i ∈ S, w i*f i :=
      Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left
        (h'.trans (hf i hi).1) (hw i hi)) ⟨j,hj,mul_lt_mul_of_pos_left ht hp⟩
    rw [← Finset.sum_mul,he,one_mul] at hi
    exact hg.2.not_gt hi

/-- Dropping zero coefficients leaves the same convex combination,
now entirely supported in the required set. -/
theorem positive_hull {Y : Set Plane} {z : ι → Plane}
    (hw : ∀ i ∈ S, 0 ≤ w i) (he : ∑ i ∈ S, w i=1)
    (hz : ∀ i ∈ S, 0 < w i → z i ∈ Y) :
    ∑ i ∈ S, w i • z i ∈ convexHull ℝ Y := by
  let P := S.filter fun i => 0 < w i
  have h₀ {i} (hi : i ∈ S) (hn : i ∉ P) : w i=0 := by
    apply le_antisymm _ (hw i hi)
    exact not_lt.mp fun h => hn (Finset.mem_filter.mpr ⟨hi,h⟩)
  have ha : ∑ i ∈ P, w i=1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) (fun _ => h₀)).trans he
  have hb : (∑ i ∈ P, w i • z i)=∑ i ∈ S, w i • z i :=
    Finset.sum_subset (Finset.filter_subset _ _) (fun _ hi hn => by rw [h₀ hi hn,zero_smul])
  rw [← hb,← Finset.centerMass_eq_of_sum_1 _ _ ha]
  exact P.centerMass_mem_convexHull (fun i hi => hw _ (Finset.mem_filter.mp hi).1)
    (by rw [ha]; exact zero_lt_one)
    (fun i hi => hz i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)

end Tile

end CNSAV.Experiment
