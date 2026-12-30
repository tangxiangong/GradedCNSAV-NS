import CNSAV.InitialLimit
import CNSAV.PhysicalSolution

/-! Uniform vanishing of the spatial Volterra coefficient on varying meshes. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {ι : Type*} {pair : ι → Element} {L : ℝ} {b₀ : ℝ → ℝ}

private theorem exact_mass (hf : PhysicalSolution x T f) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    ‖f s‖ ≤ ‖x‖ := by
  have h := (hf.dissipation s (Ioc_subset_Icc_self hs)).2
  have hi : 0 ≤ ∫ t in Ioc (0:ℝ) s, ‖grad Ω (f t)‖^2 :=
    integral_nonneg fun _ => sq_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [h,hi]

/-- At each admissible loss exponent the actual coefficient in the
nonlinear integral tends uniformly to zero. The tolerance uses only
the mass radius and the common initial modulus of the two velocities. -/
theorem Level.Smoothing.uniform_weight {l : ∀ i, Level Ω A (pair i)}
    (h : ∀ i, (l i).Smoothing x f T L b₀) (ht : 0 < T) (hp : ∀ δ, 0 < δ → 0 < b₀ δ)
    (hf : PhysicalSolution x T f) (w : ∀ i, MixedPath (l i) x)
    (he : ε ∈ Ioo (0:ℝ) (1/2)) (st : StrongBounds Ω ε C) :
    TendstoUniformly (fun s i => (w i).weight f ε s) (fun _ => 0) (𝓝[>] 0) := by
  let R := ‖x‖+1
  have hr : 0 < R := by unfold R; positivity
  have hr' : ‖x‖ ≤ R := le_add_of_nonneg_right zero_le_one
  apply Metric.tendstoUniformly_iff.mpr
  intro η hη
  let δ := (η/2/(2*R^(1-ε)))^(1/ε)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : 2*R^(1-ε)*δ^ε=η/2 := by
    unfold δ
    rw [← Real.rpow_mul (by positivity),one_div_mul_cancel he.1.ne',
      Real.rpow_one,mul_div_cancel₀ _ (by positivity)]
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (lt_min ht (hp δ hd))).filter_mono nhdsWithin_le_nhds] with s hs hs'
  intro i
  have hs₀ : s ∈ Ioc 0 T := ⟨hs,hs'.le.trans (min_le_left _ _)⟩
  have e : FieldEstimates (fields (l i).boundedness) (helm Ω) ε C :=
    st.fields_estimates (trace_density Ω) he
  have hm : ‖((w i).velocity s : Velocity Ω)‖ ≤ R :=
    ((w i).flow.mass hs₀.1.le).trans (((l i).contraction x).trans hr')
  obtain ⟨h₁,h₂,_⟩ := ((h i).initial δ hd).2 (w i) s hs₀ (hs'.le.trans (min_le_right _ _))
  have h₃ := (mul_le_mul_of_nonneg_left ((l i).scheme.sup ((w i).velocity s))
    (Real.sqrt_nonneg s)).trans h₂
  have h₄ := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
    (Real.sqrt_nonneg s)).trans h₁
  obtain ⟨hl,hu⟩ := Spatial.coefficient_bound e (l i).scheme.flux he.1 (by linarith [he.2])
    hs₀.1 (hf.regular s hs₀) ((exact_mass hf hs₀).trans hr') hm h₄ h₃
  rw [dist_zero_left,Real.norm_of_nonneg (show 0 ≤ (w i).weight f ε s from hl)]
  exact (hu.trans_eq heq).trans_lt (half_lt_self hη)

end CNSAV.Domain
