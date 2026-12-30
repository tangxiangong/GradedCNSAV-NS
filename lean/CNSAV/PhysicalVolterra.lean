import CNSAV.BochnerBounds

/-! Derivation of the singular Volterra inequality in the ambient mass norm from the two physical Bochner integrals. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {a : Heat K (helm Ω)} {t s : ℝ} {f : ℝ → Velocity Ω} {w : MixedPath l x}
    {hs : strong Ω ≤ bounded Ω}

/-- The initial operator difference is bounded in the interpolated
layer norm without any initial derivative. -/
theorem Level.Linear.initial_le (b : l.Linear a ε C) (hc : 1 ≤ C)
    (hh : 0 < l.size) (he : ε ∈ Ioo (0:ℝ) 1) (ht : 0 < t) (hx : ‖x‖ ≤ R) :
    ‖(a.E t-l.heat t) x‖ ≤ comparisonFactor ε C R*l.size^(2-2*ε)*t^(ε-1) := by
  have h := b.mass t ht
  have hl := h.trans (min_le_left _ _)
  have hr := (le_div_iff₀ ht).mp (h.trans (min_le_right _ _))
  have hd := layer_of_min (C := differenceCost C) ht hh he.1 he.2
    (norm_nonneg _) (by unfold differenceCost; linarith only [hl,hc])
    (by unfold differenceCost; linarith only [hr,sq_nonneg l.size])
  apply ((a.E t-l.heat t).le_opNorm x).trans
  apply (mul_le_mul hd hx (norm_nonneg _) ((norm_nonneg _).trans hd)).trans
  rw [mul_comm _ R,← mul_assoc,layer,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (comparison_bounds ε C R).2.1 (by positivity)) (by positivity)

/-- Scalar integration of the majorant of the two separate Bochner
norms. The coefficient of the consistency term is the exact beta integral. -/
theorem MixedPath.Duhamel.norm_le (d : w.Duhamel a f t) (he : 0 < ε) (ht : 0 < t)
    (hk : IntegrableOn (w.kernel f ε t) (Ioo 0 t))
    (h₀ : ‖(a.E t-l.heat t) x‖ ≤ M*l.size^(2-2*ε)*t^(ε-1))
    (hb : ∀ s ∈ Ioo 0 t, ‖w.transport a t s‖+‖w.nonlinear a f t s‖ ≤
      M*l.size^(2-2*ε)*betaKernel (ε/2) t s+M*w.kernel f ε t s) :
    ‖f t-w.velocity t‖ ≤ M*(1+ProbabilityTheory.beta (ε/2) (ε/2))*l.size^(2-2*ε)*t^(ε-1)+
      M*∫ s in Ioo 0 t, w.kernel f ε t s := by
  obtain ⟨hi,heq⟩ := beta_integral (half_pos he) ht
  have h₁ := hi.const_mul (M*l.size^(2-2*ε))
  have h₂ := hk.const_mul M
  have h := setIntegral_mono_on (d.transport.norm.add d.nonlinear.norm)
    (h₁.add h₂) measurableSet_Ioo hb
  change (∫ s in Ioo 0 t, ‖w.transport a t s‖+‖w.nonlinear a f t s‖) ≤
    ∫ s in Ioo 0 t, M*l.size^(2-2*ε)*betaKernel (ε/2) t s+M*w.kernel f ε t s at h
  rw [integral_add d.transport.norm d.nonlinear.norm,integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,heq,show 2*(ε/2)-1=ε-1 by ring] at h
  rw [d.identity,sub_sub]
  apply (norm_sub_le _ _).trans
  refine (add_le_add h₀ ((norm_add_le _ _).trans
    ((add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)).trans h))).trans_eq ?_
  ring

/-- The nonlinear Volterra inequality including actual integrability
of the feedback kernel. The common constants C and R arise before
any spatial or temporal mesh is chosen. -/
theorem MixedPath.volterra (m : w.Separate f R T) (d : w.Duhamel a f t)
    (b : l.Linear a ε C) (p : ContinuousStokes (fields l.boundedness) K (helm Ω) C)
    (e : FieldEstimates (fields l.boundedness) (helm Ω) ε C)
    (hh : 0 < l.size)
    (approx : ∀ v ∈ strong Ω, helm Ω v=v → ‖v-l.flux v‖ ≤ C*l.size^2*strongNorm v)
    (he : ε ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioc 0 T)
    (hf : ContinuousOn f (Icc 0 T)) (hx : ‖x‖ ≤ R) :
    IntegrableOn (w.kernel f ε t) (Ioo 0 t) ∧
    ‖f t-w.velocity t‖ ≤ comparisonFactor ε C R*(1+ProbabilityTheory.beta (ε/2) (ε/2))*
      l.size^(2-2*ε)*t^(ε-1)+comparisonFactor ε C R*∫ s in Ioo 0 t, w.kernel f ε t s := by
  have h := w.kernel_integrable m hf e he ht
  exact ⟨h,d.norm_le he.1 ht.1 h (b.initial_le e.one hh he ht.1 hx)
    (fun _ hs => w.integrands_le m b p e hh approx he ht.2 hs)⟩

end CNSAV.Domain
