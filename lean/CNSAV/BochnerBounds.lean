import CNSAV.FluxResidual
import CNSAV.StressAction

/-! Estimates on each vector-valued integrand and on their sum by the physical dual Stokes operators. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {a : Heat K (helm Ω)} {t s : ℝ} {f : ℝ → Velocity Ω} {w : MixedPath l x}
    {hs : strong Ω ≤ bounded Ω}

/-- Matrix exponential specialization of the operator difference
tested against an ambient L² input. -/
theorem Level.difference_action (l : Level Ω A e) (a : Heat K (helm Ω))
    (p : Inverse K (helm Ω)) (ht : 0 < t) (y : Velocity Ω) :
    DualAction (a.E t-l.heat t).toLinearMap y ((a.E t-l.heat t) y) := by
  have q := discrete_inverse l.space.identify l.space.mass.subtypeₗᵢ
  obtain ⟨b⟩ := q.heat_exists
  rw [Level.heat,← b.matrix ht.le]
  exact Domain.difference_action p q a b ht y

/-- Apply the dual velocity estimate to the discrete advective force. -/
theorem MixedPath.transport_le (m : w.Separate f R T) (b : l.Linear a ε C)
    (p : Inverse K (helm Ω)) (hc : 1 ≤ C) (hh : 0 < l.size)
    (he : ε ∈ Ioo (0:ℝ) 1) (ht : t ≤ T) (hs : s ∈ Ioo 0 t) :
    ‖w.transport a t s‖ ≤ R^2*s^(ε/2-1)*
      (Spatial.velocityCost ε C*l.size^(2-2*ε)*(t-s)^(ε/2-1)) := by
  have h := m s ⟨hs.1,hs.2.le.trans ht⟩
  have hr := sub_pos.mpr hs.2
  obtain ⟨hf,hn⟩ := force_weighted l.scheme.flux he hs.1 h
  obtain ⟨z,hz,hd⟩ := b.difference _ hr (w.load s) hf
  rw [hz.unique (l.difference_action a p hr (w.load s))] at hd
  rw [mul_comm]
  exact hd.trans (mul_le_mul_of_nonneg_left hn (by
    unfold Spatial.velocityCost differenceCost
    positivity))

/-- Apply the divergence bound to the genuine transport tensor,
retaining its RT consistency contribution until the last inequality. -/
theorem MixedPath.nonlinear_le (m : w.Separate f R T) (b : l.Linear a ε C)
    (p : ContinuousStokes (fields l.boundedness) K (helm Ω) C)
    (e : FieldEstimates (fields l.boundedness) (helm Ω) ε C)
    (hh : 0 < l.size)
    (approx : ∀ v ∈ strong Ω, helm Ω v=v → ‖v-l.flux v‖ ≤ C*l.size^2*strongNorm v)
    (he : ε ∈ Ioo (0:ℝ) 1) (ht : t ≤ T) (hs : s ∈ Ioo 0 t) :
    ‖w.nonlinear a f t s‖ ≤ gradientCost ε C*(t-s)^(ε/2-1)*s^(-(ε/2))*w.weight f ε s*
      (‖f s-w.velocity s‖+fluxCost C R*layer ε l.size s) := by
  have h := m s ⟨hs.1,hs.2.le.trans ht⟩
  have hr := sub_pos.mpr hs.2
  have hc := zero_le_one.trans e.one
  obtain ⟨h₁,h₂⟩ := l.flux_consistency h he hh hs.1 hc approx
  have hD := h₁.trans h₂
  obtain ⟨hf,hn⟩ := stress_weighted l.scheme.flux he hs.1 h
  obtain ⟨z,hz,hd⟩ := b.divergence _ hr _ hf
  have ha := stress_action (trace_density Ω) l.scheme.flux h.reg h.sol h.dir p a hr
  rw [hz.unique ha] at hd
  have hm : 0 ≤ w.weight f ε s := (h.coefficient_le l.scheme.flux e he.1 he.2 hs.1).1
  have hp := hs.1
  apply hd.trans
  rw [mul_assoc (_*_) _ (w.weight f ε s),
    mul_assoc (gradientCost ε C*(t-s)^(ε/2-1))]
  refine mul_le_mul_of_nonneg_left (hn.trans ?_) (by unfold gradientCost; positivity)
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl hD)
  exact mul_nonneg (by positivity) hm

/-- The sum of the two norms is controlled before any cancellation
inside the time integrals, with the same comparison constant as in
the scalar proof. -/
theorem MixedPath.integrands_le (m : w.Separate f R T) (b : l.Linear a ε C)
    (p : ContinuousStokes (fields l.boundedness) K (helm Ω) C)
    (e : FieldEstimates (fields l.boundedness) (helm Ω) ε C)
    (hh : 0 < l.size)
    (approx : ∀ v ∈ strong Ω, helm Ω v=v → ‖v-l.flux v‖ ≤ C*l.size^2*strongNorm v)
    (he : ε ∈ Ioo (0:ℝ) 1) (ht : t ≤ T) (hs : s ∈ Ioo 0 t) :
    ‖w.transport a t s‖+‖w.nonlinear a f t s‖ ≤
      comparisonFactor ε C R*l.size^(2-2*ε)*betaKernel (ε/2) t s+
      comparisonFactor ε C R*w.kernel f ε t s := by
  have h := m s ⟨hs.1,hs.2.le.trans ht⟩
  have hm := h.coefficient_le l.scheme.flux e he.1 he.2 hs.1
  have hF := w.transport_le m b p.inverse e.one hh he ht hs
  have hG := w.nonlinear_le m b p e hh approx he ht hs
  have ht' := comparison_arithmetic hs.1 hs.2 e.one ((norm_nonneg _).trans h.first)
    hh hm.1 hm.2 (norm_nonneg _) ((abs_of_nonneg (norm_nonneg _)).le.trans hF)
      ((abs_of_nonneg (norm_nonneg _)).le.trans hG)
  rw [sub_eq_add_neg,← neg_add,abs_neg,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at ht'
  exact ht'

end CNSAV.Domain
