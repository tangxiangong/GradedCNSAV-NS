import CNSAV.OperatorLimit

/-! Passage to the inverse equation and unweighted strong estimates for the limiting solution. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P G : W →L[ℝ] W} {a t s δ C h : ℝ} {m n j : ℕ}
variable [CompleteSpace W]
namespace Shifts
variable (u : Shifts K P)

/-- A fixed vector may be evaluated after taking the operator limit. -/
theorem applied (j : ℕ) (ht : 0 < t) (x : W) :
    Tendsto (fun n => u.path j n t x) atTop (𝓝 (u.limit j t x)) := by
  have h : Continuous (fun F : W →L[ℝ] W => F x) := continuous_id.clm_apply continuous_const
  exact (h.tendsto _).comp (u.converges j ht)

omit [CompleteSpace W] in
/-- Application of the shifted inverse and passage to the limit. -/
theorem shifted_limit {v : ℕ → W} {x : W} (h : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n => shifted K (u.step n) (v n)) atTop (𝓝 (K x)) := by
  have ht := (K.continuous.tendsto _).comp h
  have he := ht.add (u.small.smul h)
  rw [zero_smul,add_zero] at he
  exact he

/-- The inverse equation is preserved at every derivative order. -/
theorem equation (j : ℕ) (ht : 0 < t) (x : W) :
    K (u.limit (j+1) t x)= -u.limit j t x := by
  apply tendsto_nhds_unique (u.shifted_limit (u.applied (j+1) ht x))
  exact (u.applied j ht x).neg.congr fun n => (exponentialJet_equation (u.eq n) j x t).symm

/-- Contractivity is stable under the positive-time limit. -/
theorem contraction (ht : 0 < t) (x : W) : ‖u.limit 0 t x‖ ≤ ‖x‖ :=
  le_of_tendsto (u.applied 0 ht x).norm (Eventually.of_forall fun n => u.mass n ht.le x)

/-- The symmetry used in the density argument follows from
forward-backward cancellation on every regularization. -/
theorem symmetric (ht : 0 < t) (x y : W) : ⟪u.limit 0 t x,y⟫=⟪x,u.limit 0 t y⟫ := by
  refine tendsto_nhds_unique ((u.applied 0 ht x).inner tendsto_const_nhds)
    ((tendsto_const_nhds.inner (u.applied 0 ht y)).congr fun n => ?_)
  exact ((exponentialHeat (u.eq n)).symmetric (u.inverse.shifted (u.pos n)) ht x y).symm

/-- Integration of the regularized inverse equation does not
involve a norm of the unbounded generators. -/
theorem integral_bound (n : ℕ) (ht : 0 < t) (x : W) :
    ‖shifted K (u.step n) (u.path 0 n t x)-shifted K (u.step n) x‖ ≤ ‖x‖*t := by
  let L := shifted K (u.step n)
  have h (s : ℝ) : HasDerivAt (fun s => L (u.path 0 n s x)) (-(u.path 0 n s x)) s := by
    rw [← show L (u.path 1 n s x)= -u.path 0 n s x from exponentialJet_equation (u.eq n) 0 x s]
    simpa only [ContinuousLinearMap.zero_apply,zero_add] using
      (hasDerivAt_const s L).clm_apply (exponentialJet_strong (u.gen n) 0 x s)
  have hh := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (h s).hasDerivWithinAt)
    (fun s hs => (norm_neg _).le.trans (u.mass n hs.1 x))
    (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
  simpa only [path,exponentialJet_zero,ContinuousLinearMap.id_apply,sub_zero,Real.norm_of_nonneg ht.le]
    using hh

/-- The inverse of the time increment vanishes at least linearly. -/
theorem inverse_increment (ht : 0 < t) (x : W) :
    ‖K (u.limit 0 t x)-K x‖ ≤ ‖x‖*t :=
  le_of_tendsto ((u.shifted_limit (u.applied 0 ht x)).sub
    (u.shifted_limit (tendsto_const_nhds (x := x)))).norm
    (Eventually.of_forall fun n => u.integral_bound n ht x)

end Shifts

end CNSAV.Spatial
