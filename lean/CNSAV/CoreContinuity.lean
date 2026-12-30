import CNSAV.PlaneProduct

/-! Elementary norm estimates for the smooth approximation of Sobolev fields in a class norm. -/

namespace CNSAV.FEM
open Set Filter
open scoped Topology
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    {T : ClassNorm R} {x y : R} {f g : ℕ → R}

/-- Convergence of the errors in a class norm implies convergence
of the norms, with both endpoints in the domain. -/
theorem ClassNorm.size_limit (hx : x ∈ T.space) (hf : ∀ n, f n ∈ T.space)
    (ht : Tendsto (fun n => T.size (f n-x)) atTop (𝓝 0)) :
    Tendsto (fun n => T.size (f n)) atTop (𝓝 (T.size x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _)
  intro n
  dsimp only
  rw [Real.norm_eq_abs]
  apply abs_sub_le_iff.mpr
  have h := T.sub (hf n) (T.space.sub_mem (hf n) hx)
  rw [sub_sub_cancel] at h
  exact ⟨by linarith only [ClassNorm.plus_error (hf n) hx],by linarith only [h]⟩

/-- Differences of two approximating sequences converge to the
difference of the initial fields in the same class norm. -/
theorem ClassNorm.diff_limit (hx : x ∈ T.space) (hy : y ∈ T.space)
    (hf : ∀ n, f n ∈ T.space) (hg : ∀ n, g n ∈ T.space)
    (ht : Tendsto (fun n => T.size (f n-x)) atTop (𝓝 0))
    (hu : Tendsto (fun n => T.size (g n-y)) atTop (𝓝 0)) :
    Tendsto (fun n => T.size (f n-g n-(x-y))) atTop (𝓝 0) := by
  have hs := ht.add hu
  rw [add_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => T.nonneg _)
  intro n
  dsimp only
  rw [sub_sub_sub_comm]
  exact T.sub (T.space.sub_mem (hf n) hx) (T.space.sub_mem (hg n) hy)

end CNSAV.FEM
