import CNSAV.Duhamel
import CNSAV.Continuum

/-! Bochner integrability at both endpoints for finite-energy Navier–Stokes data. -/

namespace CNSAV.Spatial
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t s T C h : ℝ}
variable {x y : W} {u v F G : ℝ → W}
variable {X : Fields W} {ε R : ℝ}

/-- The weaker initial singularity can be integrated together with
the terminal smoothing singularity by the symmetric beta kernel. -/
theorem initial_weight (hs : 0 < s) (hst : s < t) (he : ε < 1) :
    s^(-(ε/2)) ≤ t^(1-ε)*s^(ε/2-1) := by
  have h := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hs.le hst.le (sub_nonneg.mpr he.le))
    (Real.rpow_nonneg hs.le (ε/2-1))
  rwa [← Real.rpow_add hs,show 1-ε+(ε/2-1)= -(ε/2) by ring] at h

/-- The evolved convection belongs to the Bochner space on the whole
observation interval. The proof uses skew integration by parts on the
no-slip test and the weighted velocity supremum, at fixed ε. -/
theorem Exact.integrable [CompleteSpace W] (f : Exact X K P x T R u)
    (p : ContinuousStokes X K P C) (e : FieldEstimates X P ε C)
    (he : 0 < ε) (he' : ε < 1) (a : Heat K P) (ht : t ∈ Ioc 0 T) :
    IntegrableOn (fun s => a.E (t-s) (continuousLoad X u s)) (Ioo 0 t) := by
  let A := ‖x‖^(1-ε)*(Real.sqrt (4*C*‖x‖*R))^ε
  let B := A*t^(1-ε)*gradientCost ε C*‖x‖
  have hA : 0 ≤ A := by unfold A; positivity
  have hb := (beta_integral (half_pos he) ht.1).1.const_mul B
  apply hb.mono' (f.motion.measurable p.inverse a ht.2)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have h : s ∈ Ioc 0 T := ⟨hs.1,hs.2.le.trans ht.2⟩
  have hx := (f.strong s h).1
  have hm := f.mass e p.inverse h
  have hv := e.interpolate _ (X.finite hx) (1-ε) (sub_pos.mpr he') (by linarith)
  rw [sub_sub_cancel] at hv
  have hw : s^(ε/2)*X.lp (1-ε) (u s) ≤ A :=
    lp_power hs.1 he he' (norm_nonneg _) (X.lp_nonneg _ _) hm (f.sup e p.inverse h) hv
  have hh : X.lp (1-ε) (u s) ≤ A*(t^(1-ε)*s^(ε/2-1)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (initial_weight hs.1 hs.2 he') hA)
    rw [Real.rpow_neg hs.1.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hs.1 _),
      mul_comm]
    exact hw
  have hr := sub_pos.mpr hs.2
  obtain ⟨z,hz,hz'⟩ := norm_direction (a.E (t-s) (continuousLoad X u s))
  obtain ⟨hd,hg⟩ := p.gradient a e he he' hr hz
  rw [← hz',a.symmetric p.inverse hr,continuousLoad,e.skew _ (X.finite hx)
    (f.motion.range s h) _ (X.regular hx) _ (X.regular hd)]
  apply ((neg_le_abs _).trans (e.right _ (X.finite hx) _ hd _)).trans
  have h₁ := mul_le_mul hh hg (X.gp_nonneg _ _) ((X.lp_nonneg _ _).trans hh)
  refine (mul_le_mul h₁ hm (norm_nonneg _) ((mul_nonneg
    (X.lp_nonneg _ _) (X.gp_nonneg _ _)).trans h₁)).trans_eq ?_
  dsimp only [B,betaKernel]
  ring

end CNSAV.Spatial
