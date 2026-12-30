import CNSAV.DyadicPatches
import CNSAV.BoxMesh

/-! The resolved triangles and single unresolved corner tile of the dyadic meshes. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}
variable {D : Tile (2^k)}

/-- The lower triangle containing the origin. -/
def corner (k : ℕ) : Tile (2^k) := ⟨⟨0,by positivity⟩,⟨0,by positivity⟩,false⟩

/-- Strict membership in the corner element. -/
theorem corner_mem (k : ℕ) (x : Plane) :
    F x ∈ interior (corner k).triangle.cell ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0+x 1 < pitch k := by
  have h : 0 < (2:ℝ)^k := by positivity
  rw [Tile.inside,pitch,← one_div,lt_div_iff₀ h]
  simp [corner,Fin.forall_fin_succ,line,Tile.floor,gridCoord_apply]
  rw [add_mul,mul_comm (x 0),mul_comm (x 1)]
  have ha : 0 < (2:ℝ)^k*x 0 ↔ 0 < x 0 := mul_pos_iff_of_pos_left h
  have hb : 0 < (2:ℝ)^k*x 1 ↔ 0 < x 1 := mul_pos_iff_of_pos_left h
  constructor
  · rintro ⟨⟨a,_⟩,⟨b,_⟩,_,c⟩
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    have h₀ := ha.mpr a
    have h₁ := hb.mpr b
    exact ⟨⟨a,by linarith⟩,⟨b,by linarith⟩,add_pos h₀ h₁,c⟩

/-- For paper indices exceeding `k`, even the entire open patch
is inside the open corner element. -/
theorem tail_corner (hn : k ≤ n) : patchSet n ⊆ interior (corner k).triangle.cell := by
  intro z hz
  obtain ⟨x,rfl⟩ := F.surjective z
  obtain ⟨a,b,c⟩ := (patch_mem n x).mp hz
  exact (corner_mem k x).mpr ⟨(pitch_pos _).trans a,b,c.trans_le (pitch_anti hn)⟩

/-- At depth `k` all coarser pitches are integral in grid units. -/
theorem lattice_pitch (hn : n ≤ k) :
    ((2^k:ℕ):ℝ)*pitch n=(((2^(k-n)):ℕ):ℝ) := by
  simp only [pitch,Nat.cast_pow,Nat.cast_ofNat]
  nth_rw 1 [← Nat.sub_add_cancel hn,pow_add]
  field_simp

/-- Physical parameter test in grid units for a resolved patch. -/
theorem patch_lines (hn : n < k) (x : Plane) :
    x ∈ patchSet n ↔
      (↑(2^(k-(n+1)) : ℕ):ℝ) < line (2^k) 0 x ∧ 0 < line (2^k) 1 x ∧
        line (2^k) 2 x < (↑(2^(k-n) : ℕ):ℝ) := by
  have h : 0 < ((2^k:ℕ):ℝ) := by positivity
  obtain ⟨y,rfl⟩ := F.surjective x
  rw [patch_mem,← lattice_pitch hn,← lattice_pitch hn.le]
  change _ ↔ _ < gridCoord _ 0 _ ∧ 0 < gridCoord _ 1 _ ∧
    gridCoord _ 0 _+gridCoord _ 1 _ < _
  rw [gridCoord_apply,gridCoord_apply,F.symm_apply_apply,← mul_add,
    mul_lt_mul_iff_right₀ h,mul_lt_mul_iff_right₀ h,mul_pos_iff_of_pos_left h]

/-- The cuts of a resolved patch miss the interior of every fine cell. -/
theorem resolved (hn : n < k) (D : Tile (2^k)) :
    interior D.triangle.cell ⊆ patchSet n ∨ Disjoint (interior D.triangle.cell) (patchSet n) := by
  rcases D.separates 0 (2^(k-(n+1))) with ha|ha
  · exact Or.inr (disjoint_left.mpr fun x hx h => (ha x hx).not_gt ((patch_lines hn x).mp h).1)
  rcases D.separates 1 0 with hb|hb
  · simp only [Nat.cast_zero] at hb
    exact Or.inr (disjoint_left.mpr fun x hx h => (hb x hx).not_gt ((patch_lines hn x).mp h).2.1)
  simp only [Nat.cast_zero] at hb
  rcases D.separates 2 (2^(k-n)) with hc|hc
  · exact Or.inl fun x hx => (patch_lines hn x).mpr ⟨ha x hx,hb x hx,hc x hx⟩
  · exact Or.inr (disjoint_left.mpr fun x hx h => (hc x hx).not_gt ((patch_lines hn x).mp h).2.2)

end CNSAV.Experiment
