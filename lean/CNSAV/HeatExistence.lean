import CNSAV.InitialProjection

/-! Real-variable construction of the projected heat evolution on the ambient Hilbert space. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P G : W →L[ℝ] W} {a t s δ C h : ℝ} {m n j : ℕ}
variable [CompleteSpace W]
namespace Shifts
variable (u : Shifts K P)

/-- The initial value is the projection even for data in the
kernel. Values at negative times are irrelevant. -/
noncomputable def evolution (u : Shifts K P) (t : ℝ) :=
  if 0 < t then (u.limit 0 t).comp P else P

/-- Successive strong derivatives on the positive half-line. -/
theorem derivative (j : ℕ) (ht : 0 < t) (x : W) :
    HasDerivAt (fun s => u.limit j s x) (u.limit (j+1) t x) t := by
  simpa only [map_zero,add_zero] using (u.differentiates j ht).clm_apply (hasDerivAt_const t x)

/-- Differentiation of the projected trajectory, locally away from
the endpoint at which only strong continuity is asserted. -/
theorem first_derivative (ht : 0 < t) (x : W) :
    HasDerivAt (fun s => u.evolution s x) (u.limit 1 t (P x)) t := by
  refine (u.derivative 0 ht (P x)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [evolution,if_pos hs,ContinuousLinearMap.comp_apply]

/-- Strong continuity including zero by approximation in mass. -/
theorem continuous (x : W) : ContinuousOn (fun s => u.evolution s x) (Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl|ht
  · rw [Metric.continuousWithinAt_iff]
    intro ε he
    obtain ⟨a,ha,h⟩ := u.projected_increment x he
    refine ⟨a,ha,?_⟩
    intro s hs hsa
    rcases (show 0 ≤ s from hs).eq_or_lt with rfl|hs
    · rwa [dist_self]
    rw [Real.dist_eq,sub_zero,abs_of_pos hs] at hsa
    rw [dist_eq_norm,evolution,if_pos hs,ContinuousLinearMap.comp_apply,
      evolution,if_neg (lt_irrefl _)]
    exact h _ hs hsa
  exact (u.first_derivative ht x).continuousAt.continuousWithinAt

/-- Strong solution of the homogeneous heat problem with the
given inverse, including derivatives through third order. -/
noncomputable def heat (u : Shifts K P) : Heat K P where
  E := u.evolution
  first t x := u.limit 1 t (P x)
  second t x := u.limit 2 t (P x)
  zero := by rw [evolution,if_neg (lt_irrefl _)]
  cont := u.continuous
  d₁ x _ ht := u.first_derivative ht x
  d₂ x _ ht := u.derivative 1 ht (P x)
  d₃ x _ ht := (u.derivative 2 ht (P x)).differentiableAt
  ode x t ht := by
    rw [evolution,if_pos ht,ContinuousLinearMap.comp_apply]
    exact u.equation 0 ht (P x)

end Shifts

/-- Existence from the inverse identities alone. The proof uses
Lax–Milgram, bounded exponentials and the real-variable comparison
of two regularizations. -/
theorem Inverse.heat_exists (p : Inverse K P) : Nonempty (Heat K P) := by
  obtain ⟨u⟩ := p.shifts
  exact ⟨u.heat⟩

end CNSAV.Spatial
