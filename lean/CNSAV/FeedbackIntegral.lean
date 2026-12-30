import CNSAV.MixedDuhamel
import CNSAV.TimeLebesgue

/-! Measurability and endpoint integrability of the feedback term with the actual two velocities. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {a : Heat K (helm Ω)} {t s : ℝ} {f : ℝ → Velocity Ω} {w : MixedPath l x}
    {hs : strong Ω ≤ bounded Ω}

/-- The manuscript coefficient on the actual projected path at time s. -/
noncomputable def MixedPath.weight (w : MixedPath l x) (f : ℝ → Velocity Ω) (ε s : ℝ) :=
  coefficient (fields l.boundedness) l.flux ε s (f s) (w.velocity s)

/-- The full singular feedback term of the mass comparison. -/
noncomputable def MixedPath.kernel (w : MixedPath l x) (f : ℝ → Velocity Ω) (ε t s : ℝ) :=
  feedback (ε/2) t s (w.weight f ε s) ‖f s-w.velocity s‖

/-- The two individual bounds needed by the comparison at each positive
time. This is obtained from the weighted solutions before taking a difference. -/
def MixedPath.Separate (w : MixedPath l x) (f : ℝ → Velocity Ω) (R T : ℝ) :=
  ∀ s ∈ Ioc 0 T, PairAt (fields l.boundedness) (helm Ω) l.flux R s (f s) (w.velocity s)

/-- Continuity of the weakly singular integrand on the open interval
using local supremum norm bounds and strong mass continuity. -/
theorem MixedPath.kernel_continuous (m : w.Separate f R T) (hf : ContinuousOn f (Icc 0 T))
    (he : ε ∈ Ioo (0:ℝ) 1) (ht : t ≤ T) : ContinuousOn (w.kernel f ε t) (Ioo 0 t) := by
  have hm (s) (h : s ∈ Ioo 0 t) := m s ⟨h.1,h.2.le.trans ht⟩
  have h₁ := (hf.mono (Icc_subset_Icc_right ht)).mono Ioo_subset_Icc_self
  have h₂ : Continuous (fun s => (w.velocity s : Velocity Ω)) :=
    continuous_subtype_val.comp w.flow.cont
  have hr : 1-ε ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr he.2,sub_lt_self _ he.1⟩
  have hu := normAt_on (R := R) h₁
    (fun s h => ⟨l.boundedness (hm s h).reg,(hm s h).sup⟩) hr
  have hv := normAt_on (R := R) (l.flux.continuous.comp h₂).continuousOn
    (fun s h => ⟨l.scheme.flux.bounded _,(hm s h).projected⟩) hr
  have hw : ContinuousOn (w.weight f ε) (Ioo 0 t) :=
    (continuousOn_id.rpow_const (fun _ h => Or.inl h.1.ne')).mul (hu.add hv)
  exact ((((continuousOn_const.sub continuousOn_id).rpow_const
    (fun _ h => Or.inl (sub_pos.mpr h.2).ne')).mul
    (continuousOn_id.rpow_const (fun _ h => Or.inl h.1.ne'))).mul hw).mul
      (h₁.sub h₂.continuousOn).norm

/-- The mass error is bounded at zero. Both endpoint singularities
are dominated by one integrable beta kernel on each observation interval. -/
theorem MixedPath.kernel_integrable (m : w.Separate f R T) (hf : ContinuousOn f (Icc 0 T))
    (e : FieldEstimates (fields l.boundedness) (helm Ω) ε C)
    (he : ε ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioc 0 T) :
    IntegrableOn (w.kernel f ε t) (Ioo 0 t) := by
  have hb := (beta_integral (half_pos he.1) ht.1).1.const_mul (t^(1-ε)*(2*R)^2)
  have hc := w.kernel_continuous m hf he ht.2
  apply hb.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have p := m s ⟨hs.1,hs.2.le.trans ht.2⟩
  have hR := (norm_nonneg _).trans p.first
  have hw := p.coefficient_le l.scheme.flux e he.1 he.2 hs.1
  have hz : ‖f s-w.velocity s‖ ≤ 2*R :=
    (norm_sub_le _ _).trans ((add_le_add p.first p.second).trans_eq (two_mul R).symm)
  have htp := ht.1
  have hr := hs.1
  have ht' := sub_pos.mpr hs.2
  have h₁ := mul_le_mul_of_nonneg_left (initial_weight hr hs.2 he.2)
    (Real.rpow_nonneg ht'.le (ε/2-1))
  have h₂ := mul_le_mul hw.2 hz (norm_nonneg _) (by positivity)
  have h := mul_le_mul h₁ h₂ (mul_nonneg hw.1 (norm_nonneg _)) (by positivity)
  have h₀ : 0 ≤ w.weight f ε s := hw.1
  unfold MixedPath.kernel feedback
  rw [Real.norm_of_nonneg (by positivity),mul_assoc (_*_) (w.weight f ε s)]
  apply h.trans_eq
  dsimp only [betaKernel]
  ring

end CNSAV.Domain
