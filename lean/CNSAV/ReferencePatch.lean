import CNSAV.ScaledReference
import CNSAV.Grading

/-! Consistency on the actual two-step patch of a graded partition.
All terms refer to the same Galerkin solution, without a separate
assumption about the midpoint, the mean or the extrapolation. -/

namespace CNSAV.Paper
open Set MeasureTheory

variable {H V E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {N n cut : ℕ} {t : ℕ → ℝ} {τ α K R A T : ℝ}

/-- Local ratio on the step with left index n. -/
noncomputable def relStep (t : ℕ → ℝ) (n : ℕ) := (t (n+1)-t n)/t (n+1)

/-- One bound for the solution and the Taylor remainders on a time patch. -/
noncomputable def patchCap (g : Grid N t τ α) (K R : ℝ) :=
  (4+g.grade^2)*(g.nodeRatio^3*Flow.pointCap 2 K R)

/-- Reference quantities needed for the mass and gradient residuals. -/
structure Patch (J : H ≃L[ℝ] V) (u : ℝ → V) (t : ℕ → ℝ) (cut n : ℕ) (C : ℝ) : Prop where
  /-- Three spatial bounds on the integral mean. -/
  mean : Scaled J (t (n+1)) (meanAt t u n) C
  /-- The fluctuation starts one power higher in the local ratio. -/
  fluct : ∀ s ∈ Icc (t n) (t (n+1)),
    Scaled J (t (n+1)) (u s-meanAt t u n) (C*relStep t n)
  /-- Consistency of the prescribed velocity weight with the integral mean. -/
  stage : Scaled J (t (n+1)) (stageValue cut t (u ∘ t) (n+1)-meanAt t u n)
    (C*(relStep t n)^2)
  /-- Consistency of the stage at the physical midpoint. -/
  mid : Scaled J (t (n+1)) (stageValue cut t (u ∘ t) (n+1)-midAt t u (n+1))
    (C*(relStep t n)^2)
  /-- Extrapolation from the two previous samples. -/
  extrap : Scaled J (t (n+1)) (history t (u ∘ t) n-meanAt t u n)
    (C*(relStep t n)^2)

/-- Uniform comparisons on the patch, with no reference to numerical errors. -/
theorem Grid.patch_geometry (g : Grid N t τ α) (zero : t 0=0)
    (inc : ∀ i < N+2, t i < t (i+1)) (lo : 2 ≤ n) (hi : n < N+2) :
    0 < t (n-1) ∧ t (n-1) < t n ∧ t (n+1) ≤ g.nodeRatio*t (n-1) ∧
    t n-t (n-1) ≤ g.grade^2*(t (n+1)-t n) ∧
    t (n+1)-t n ≤ g.stepRatio*(t n-t (n-1)) := by
  have h₁ := inc 0 (by omega)
  rw [zero] at h₁
  have h₂ := inc (n-1) (by omega)
  have h₃ := g.step_envelope zero inc hi (n-1) (Nat.sub_le _ _)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h₂ h₃
  have h₄ := (g.adjacentNodes (n-2) (by omega)).2
  have h₅ := (g.adjacentSteps (n-2) (by omega)).1
  rw [show n-2+3=n+1 by omega,show n-2+1=n-1 by omega] at h₄
  rw [show n-2+3=n+1 by omega,Nat.sub_add_cancel lo] at h₅
  exact ⟨h₁.trans_le (nodes_mono inc (by omega) (by omega)),h₂,h₄,h₃,h₅⟩

variable {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {u₀ : V} {u : ℝ → V}
    (f : Flow J B u₀ u) (prod : Flow.Products J B K) (init : ‖u₀‖^2 ≤ R)
    (g : Grid N t τ α) (zero : t 0=0) (inc : ∀ i < N+2, t i < t (i+1))

include f prod init
/-- The patch coefficient dominates the unscaled pointwise bound. -/
theorem Flow.patch_cap (g : Grid N t τ α) :
    1 ≤ Flow.pointCap 2 K R ∧ Flow.pointCap 2 K R ≤ g.nodeRatio^3*Flow.pointCap 2 K R ∧
      g.nodeRatio^3*Flow.pointCap 2 K R ≤ patchCap g K R := by
  have h := (f.pointwise prod init 2 (le_refl 2) zero_lt_one).1
  have hr := one_le_pow₀ (n := 3) g.nodeRatio_pos
  have hi := le_mul_of_one_le_left (zero_le_one.trans h) hr
  exact ⟨h,hi,le_mul_of_one_le_left ((zero_le_one.trans h).trans hi)
    (by linarith [sq_nonneg g.grade])⟩

include zero inc
private theorem mapped (cut : ℕ) (lo : 2 ≤ n) (hi : n < N+2)
    {D : V →L[ℝ] E} (hd : InScale J (t (n+1)) D) :
    let C := patchCap g K R
    let r := relStep t n
    let M := meanAt t u n
    let Z := stageValue cut t (u ∘ t) (n+1)
    ‖D M‖ ≤ C ∧
    (∀ s ∈ Icc (t n) (t (n+1)), ‖D (u s-M)‖ ≤ C*r) ∧
    ‖D (Z-M)‖ ≤ C*r^2 ∧ ‖D (Z-midAt t u (n+1))‖ ≤ C*r^2 ∧
    ‖D (history t (u ∘ t) n-M)‖ ≤ C*r^2 := by
  intro C r M Z
  obtain ⟨hp,ha,cmp,steps,_⟩ := g.patch_geometry zero inc lo hi
  have hb := inc n hi
  have ht := hp.trans (ha.trans hb)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hb.le) ht.le
  have hs := hp.trans ha
  have d := f.taylor prod init hp ht g.nodeRatio_pos cmp hd
  have hmean := meanAt_map D f.cont hb
  have hC := (f.patch_cap prod init g).2.2
  have hθ := (weights_bounds cut hs.le hb).1
  have h₁ : ‖D M‖ ≤ C := by
    have q := meanAt_norm (u := fun s => D (u s)) hb
      (fun s h => d.size s ⟨ha.le.trans h.1,h.2⟩)
    rw [meanAt,hmean,inv_smul_smul₀ (sub_pos.mpr hb).ne'] at q
    exact q.trans hC
  refine ⟨h₁,?_,?_⟩
  · intro s h
    rw [map_sub]
    exact (d.fluctuation ha.le hb ht hmean h).trans (mul_le_mul_of_nonneg_right hC hr)
  · obtain ⟨a,b,c⟩ := d.affine ha hb ht steps (by linarith only [hθ.1]) hθ.2
      (regular_weight_offset cut lo hs.le hb) hmean
    have pos := (f.patch_cap prod init g).1.trans (f.patch_cap prod init g).2.1
    have h₃ : 3*(g.nodeRatio^3*Flow.pointCap 2 K R)*r^2 ≤ C*r^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg g.grade]) (zero_le_one.trans pos)
    simp only [Z,M,stageValue,stage,midAt,history,if_neg (not_lt.mpr lo),
      Nat.add_sub_cancel,Function.comp_apply,map_sub,map_add,map_smul]
    exact ⟨a.trans h₃,b.trans h₃,c⟩

/-- Construct all three versions of the affine consistency estimate and
the first-order fluctuation estimate from the original differential equation. -/
theorem Flow.patch (cut : ℕ) (lo : 2 ≤ n) (hi : n < N+2) :
    Patch J u t cut n (patchCap g K R) := by
  have h := inc 0 (by omega)
  rw [zero] at h
  have hb := (h.trans_le (nodes_mono inc (by omega : 1 ≤ n+1) hi)).le
  obtain ⟨m,fm,sm,mm,xm⟩ := mapped f prod init g zero inc cut lo hi (InScale.mass J _)
  obtain ⟨a,fa,sa,ma,xa⟩ := mapped f prod init g zero inc cut lo hi (InScale.grad J _)
  obtain ⟨b,fb,sb,mb,xb⟩ := mapped f prod init g zero inc cut lo hi (InScale.image J hb)
  exact ⟨scaled_of_maps hb m a b,
    fun s hs => scaled_of_maps hb (fm s hs) (fa s hs) (fb s hs),
    scaled_of_maps hb sm sa sb,scaled_of_maps hb mm ma mb,scaled_of_maps hb xm xa xb⟩

end CNSAV.Paper
