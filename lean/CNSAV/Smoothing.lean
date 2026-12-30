import CNSAV.JetInduction

/-! Pointwise recovery of the Stokes images of all time derivatives.
The maximal order in the argument ranges over a finite prefix of derivatives,
never over a family of spatial meshes. -/

namespace CNSAV.Paper.Flow
open Finset Set
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u : ℝ → V}
    {j k : ℕ} {t T K M R : ℝ}

/-- A common binomial coefficient bound through a finite order. -/
noncomputable def weights (j : ℕ) := ∑ i ∈ range (j+1), weightSum i

/-- Pointwise Stokes image bound for the rescaled derivatives. -/
noncomputable def imageCap (j : ℕ) (K M : ℝ) :=
  1+2*M+2*(weights j)^2*K*M^2

/-- Uniform coefficient for the mass, gradient and Stokes image of any
time derivative up to j, as a function of two spatial bounds alone. -/
noncomputable def pointCap (j : ℕ) (K R : ℝ) :=
  let M := majorant K R (j+2)
  imageCap j K M

private theorem quadratic {x K M : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (h : x^2 ≤ 2*M+K*x) : x ≤ 1+2*M+K := by
  rcases le_or_gt x 1 with hl|hl
  · linarith
  have h' := mul_le_mul_of_nonneg_left hl.le hM
  have hw : x ≤ 2*M+K := le_of_mul_le_mul_right (by linarith only [h,h']) (zero_lt_one.trans hl)
  linarith

private theorem mass_le {x M : ℝ} (hM : 1 ≤ M) (h : x^2 ≤ M) : x ≤ M := by
  nlinarith [sq_nonneg (x-1)]

variable (f : Flow J B u₀ u) (prod : Products J B K)
include f prod

/-- Take the largest weighted Stokes image among orders through j. The
product estimate is linear in that maximum after squaring. -/
theorem stokes_image (b : Bounds J u (j+2) T M) (ht : t ∈ Icc 0 T) (hk : k ≤ j) :
    t*‖stokesOperator J (jet u k t)‖ ≤ imageCap j K M := by
  let X i := t*‖stokesOperator J (jet u i t)‖
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range (j+1)) X ⟨k,mem_range.mpr (by omega)⟩
  have hij := mem_range.mp hi
  have ht₀ := ht.1
  have hK := prod.nonneg
  have hM := b.one
  have hM₀ : 0 ≤ M := by linarith
  have hX : 0 ≤ X i := mul_nonneg ht₀ (norm_nonneg _)
  apply (hmax k (mem_range.mpr (by omega))).trans
  refine quadratic hM₀ (show 0 ≤ 2*(weights j)^2*K*M^2 by positivity) ?_
  have hnext : (t*‖rate u i t‖)^2 ≤ M := by
    have h := b.mass (i+1) (by omega) t ht
    simpa only [massSq,jet,rate,pow_succ',mul_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht₀] using h
  let v l := B (jet u l t) (jet u (i-l) t)
  let F := ∑ l ∈ range (i+1), (i.choose l : ℝ) • v l
  have hw (n) : 0 ≤ weightSum n := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hwi : weightSum i ≤ weights j := single_le_sum (fun n _ => hw n) hi
  have hw₀ := (hw i).trans hwi
  obtain ⟨l,hl,hv⟩ := maximal_term i v
  have hlm : ‖jet u l t‖ ≤ M := mass_le hM (b.mass l (by omega) t ht)
  have hlg := b.grad (i-l) (by omega) t ht
  have hlx : X l ≤ X i := hmax l (mem_range.mpr (by omega))
  have hB : t^2*‖v l‖^2 ≤ K*M^2*X i := by
    apply (mul_le_mul_of_nonneg_left (prod.strong _ _) (sq_nonneg t)).trans
    have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hlm hK) hlx
      (show 0 ≤ X l by unfold X; positivity) (by positivity)
    have h₂ := mul_le_mul h₁ hlg (mul_nonneg ht₀ (grad_nonneg _ _ _ _)) (by positivity)
    dsimp only [X,gradSq] at h₂ ⊢
    linarith only [h₂]
  have hf : (t*‖F‖)^2 ≤ (weights j)^2*(K*M^2*X i) := by
    have h := hv.trans (mul_le_mul_of_nonneg_right hwi (norm_nonneg _))
    apply (pow_le_pow_left₀ (mul_nonneg ht₀ (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h ht₀) 2).trans
    rw [mul_pow,mul_pow,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  have split : stokesOperator J (jet u i t) = -F-rate u i t :=
    eq_sub_of_add_eq' (f.scaled_equation i t)
  have tri : X i ≤ t*‖F‖+t*‖rate u i t‖ := by
    unfold X
    rw [split,← mul_add]
    apply mul_le_mul_of_nonneg_left _ ht₀
    simpa only [norm_neg] using norm_sub_le (-F) (rate u i t)
  have hs := pow_le_pow_left₀ hX tri 2
  linarith only [hs,hf,hnext,sq_nonneg (t*‖F‖-t*‖rate u i t‖)]

/-- The three scaled norms used in the time consistency estimates. -/
theorem pointwise (init : ‖u₀‖^2 ≤ R) (j : ℕ) (hk : k ≤ j) (ht : 0 < t) :
    1 ≤ pointCap j K R ∧
    t^k*‖iteratedDeriv k u t‖ ≤ pointCap j K R ∧
    t^k*Real.sqrt t*‖J.symm (iteratedDeriv k u t)‖ ≤ pointCap j K R ∧
    t^k*t*‖stokesOperator J (iteratedDeriv k u t)‖ ≤ pointCap j K R := by
  let M := majorant K R (j+2)
  have b := (f.regularity prod init (j+2) t).1
  have hM : 1 ≤ M := b.one
  have hK := prod.nonneg
  have hle : M ≤ pointCap j K R := by
    change M ≤ imageCap j K M
    unfold imageCap
    linarith only [hM,show 0 ≤ 2*(weights j)^2*K*M^2 by positivity]
  have mem : t ∈ Icc (0:ℝ) t := ⟨ht.le,le_rfl⟩
  have hm : ‖jet u k t‖ ≤ M := mass_le hM (b.mass _ (by omega) t mem)
  have hg : Real.sqrt t*‖J.symm (jet u k t)‖ ≤ M := by
    apply mass_le hM
    rw [mul_pow,Real.sq_sqrt ht.le]
    exact b.grad _ (by omega) t mem
  have hi := f.stokes_image prod b mem hk
  simp only [jet,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht.le _)] at hm hg hi
  refine ⟨hM.trans hle,hm.trans hle,?_,?_⟩
  · exact (le_of_eq (by ring)).trans (hg.trans hle)
  · exact (le_of_eq (by ring)).trans hi

end CNSAV.Paper.Flow
