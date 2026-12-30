import CNSAV.HeatComposition

/-! Operator and strong estimates stated for the same homogeneous evolution on the whole nonnegative time axis. -/

namespace CNSAV.Spatial
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {K P : W →L[ℝ] W} {X : Fields W} {E : ℝ → W →L[ℝ] W}

/-- Strong and operator estimates for a homogeneous Stokes evolution
E on the mass space. P is its value at zero, and X supplies the
physical gradient norm. The estimates allow unprojected mass data. -/
structure HeatEstimates (X : Fields W) (P : W →L[ℝ] W) (E : ℝ → W →L[ℝ] W) : Prop where
  /-- The zero-time projection is retained in both energy balances. -/
  initial : E 0=P
  /-- Derivatives in operator norm, with the midpoint factorization. -/
  operators : ∀ t : ℝ, 0 < t →
    HasDerivAt E (deriv E t) t ∧ HasDerivAt (deriv E) (deriv (deriv E) t) t ∧
    deriv (deriv E) t=(deriv E (t/2)).comp (deriv E (t/2)) ∧
    ‖E t‖ ≤ 1 ∧ ‖deriv E t‖ ≤ 1/t ∧ ‖deriv (deriv E) t‖ ≤ 4/t^2
  /-- The derivatives of the actual velocity and its derivative,
  including the pointwise weighted bounds through second order. -/
  strong : ∀ (x : W) (t : ℝ), 0 < t →
    HasDerivAt (fun s => E s x) (deriv E t x) t ∧
    HasDerivAt (fun s => deriv E s x) (deriv (deriv E) t x) t ∧
    ‖E t x‖ ≤ ‖x‖ ∧ 2*t*(X.grad (E t x))^2 ≤ ‖x‖^2 ∧
    t*‖deriv E t x‖ ≤ ‖x‖ ∧ t^2*‖deriv (deriv E) t x‖ ≤ 4*‖x‖
  /-- Exact mass and Dirichlet balances with convergence of both
  dissipation integrals, including the one beginning at zero. -/
  integrals : ∀ (x : W) (t : ℝ), 0 < t →
    (IntegrableOn (fun s => (X.grad (E s x))^2) (Ioc 0 t) ∧
      ‖E t x‖^2+2*(∫ s in Ioc 0 t, (X.grad (E s x))^2)=‖P x‖^2) ∧
    (IntegrableOn (fun s => ‖deriv E s x‖^2) (Ioc (t/2) t) ∧
      (X.grad (E t x))^2+2*(∫ s in Ioc (t/2) t, ‖deriv E s x‖^2)=
        (X.grad (E (t/2) x))^2)

/-- Transfer the homogeneous energy tests to any representative E
on the nonnegative half-line. In particular, the projected matrix
exponential can be used directly without fixing its negative-time values. -/
theorem Conforming.heat_estimates (m : Conforming X K P)
    (u : Heat K P) (h : EqOn E u.E (Ici 0)) : HeatEstimates X P E := by
  have eq (t : ℝ) (ht : 0 < t) : E =ᶠ[𝓝 t] u.E :=
    (eventually_gt_nhds ht).mono fun _ hs => h hs.le
  have first (t : ℝ) (ht : 0 < t) (x : W) : deriv E t x=u.first t x := by
    rw [(eq t ht).deriv_eq,u.deriv_apply m.inverse ht]
  have second (t : ℝ) (ht : 0 < t) (x : W) : deriv (deriv E) t x=u.second t x := by
    rw [(eq t ht).deriv.deriv_eq,u.second_apply m.inverse ht]
  refine ⟨(h (mem_Ici.mpr le_rfl)).trans u.zero,?_,?_,?_⟩
  · intro t ht
    have he := eq t ht
    obtain ⟨d₁,d₂,_⟩ := u.operator_derivatives m.inverse ht
    rw [he.deriv_eq,he.deriv.deriv_eq,(eq _ (half_pos ht)).deriv_eq,he.eq_of_nhds]
    exact ⟨d₁.congr_of_eventuallyEq he,d₂.congr_of_eventuallyEq he.deriv,
      u.second_half m.inverse ht,m.operator_bounds u ht⟩
  · intro x t ht
    have hw := m.weighted u x ht
    rw [first t ht,second t ht,h ht.le]
    refine ⟨(u.d₁ x _ ht).congr_of_eventuallyEq ((eq t ht).mono fun s hs =>
      congrArg (fun a : W →L[ℝ] W => a x) hs), (u.d₂ x _ ht).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun s hs => first s hs x), u.mass m.inverse x ht.le,
      hw.1,hw.2,?_⟩
    rw [← u.second_apply m.inverse ht]
    have hb := ((deriv (deriv u.E) t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (m.operator_bounds u ht).2.2 (norm_nonneg _))
    apply (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq
    field_simp
  · intro x t ht
    have eg : (fun s => (X.grad (E s x))^2) =ᵐ[volume.restrict (Ioc 0 t)]
        (fun s => (X.grad (u.E s x))^2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [h hs.1.le]
    have ef : (fun s => ‖deriv E s x‖^2) =ᵐ[volume.restrict (Ioc (t/2) t)]
        (fun s => ‖u.first s x‖^2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [first s ((half_pos ht).trans hs.1)]
    obtain ⟨⟨hg,ag⟩,hf,af⟩ := m.dissipation u x ht
    rw [h ht.le,h (half_pos ht).le,integral_congr_ae eg,integral_congr_ae ef]
    exact ⟨⟨hg.congr eg.symm,ag⟩,hf.congr ef.symm,af⟩

end CNSAV.Spatial
