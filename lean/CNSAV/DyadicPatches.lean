import CNSAV.Parallelogram
import CNSAV.BubbleNormalization

/-! The exact nested length scales and disjoint open triangles for the fixed critical datum. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

/-- Length `2⁻ⁿ` at subdivision depth `n`, starting at unit length. -/
noncomputable def pitch (n : ℕ) := ((2:ℝ)^n)⁻¹

/-- Every dyadic pitch is positive. -/
theorem pitch_pos (n : ℕ) : 0 < pitch n := by unfold pitch; positivity

/-- Exact bisection of the pitch. -/
theorem pitch_half (n : ℕ) : 2*pitch (n+1)=pitch n := by
  unfold pitch
  rw [pow_succ]
  field_simp

/-- The dyadic lengths decrease. -/
theorem pitch_anti : Antitone pitch := by
  intro i j h
  unfold pitch
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- The triangle at index `n` is the paper's `K_{n+1}`. -/
noncomputable def patch (n : ℕ) :=
  slant (pitch (n+1) • axis 0) (pitch_pos (n+1)).ne'

/-- Open support of one stream, in physical coordinates. -/
def patchSet (n : ℕ) := interior (patch n).cell

/-- The three parameter inequalities for a point in a patch. -/
theorem patch_mem (n : ℕ) (x : Plane) :
    F x ∈ patchSet n ↔ pitch (n+1) < x 0 ∧ 0 < x 1 ∧ x 0+x 1 < pitch n := by
  set d := pitch (n+1)
  have hd : 0 < d := pitch_pos _
  let y := d⁻¹ • (x-d • axis 0)
  have h : (patch n).map y=F x := by
    rw [patch,slant_map]
    exact congrArg F (show d • axis 0+d • y=x by rw [show d • y=x-d • axis 0 from
      smul_inv_smul₀ hd.ne' _,add_sub_cancel])
  have h₀ : y 0=(x 0-d)/d := by simp [y,axis,div_eq_mul_inv,mul_comm]
  have h₁ : y 1=x 1/d := by simp [y,axis,div_eq_mul_inv,mul_comm]
  unfold patchSet
  rw [← h,Triangle.map_inside,reference_open,h₀,h₁,← add_div,div_lt_iff₀ hd,one_mul,
    div_pos_iff_of_pos_right hd,div_pos_iff_of_pos_right hd,sub_pos]
  have h₂ : 2*d=pitch n := pitch_half _
  exact and_congr_right fun _ => and_congr_right fun _ => by constructor <;> intro <;> linarith

/-- All patches lie in the open problem domain, including the first. -/
theorem patch_inside (n : ℕ) : patchSet n ⊆ box.region := by
  intro x hx
  obtain ⟨y,rfl⟩ := F.surjective x
  obtain ⟨h₀,h₁,h₂⟩ := (patch_mem n y).mp hx
  have hp := (pitch_pos _).trans h₀
  have hu : pitch n ≤ 1 := by simpa [pitch] using pitch_anti (Nat.zero_le n)
  rw [box_mem]
  exact ⟨⟨hp,by linarith⟩,h₁,by linarith⟩

/-- Every two different patches have disjoint interiors. -/
theorem patch_disjoint : Pairwise (fun i j => Disjoint (patchSet i) (patchSet j)) := by
  have h (i j : ℕ) (hij : i < j) : Disjoint (patchSet i) (patchSet j) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,rfl⟩ := F.surjective x
    have h₁ := ((patch_mem i y).mp hx).1
    obtain ⟨_,h₂,h₃⟩ := (patch_mem j y).mp hy
    exact (not_lt_of_ge (pitch_anti hij)) (h₁.trans ((lt_add_of_pos_right _ h₂).trans h₃))
  exact fun i j hij => (lt_or_gt_of_ne hij).elim (h i j) fun ht => (h j i ht).symm

end CNSAV.Experiment
