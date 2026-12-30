import CNSAV.PatchDecay

/-! An independent H¹ obstruction from weak integration by parts against the individual streams. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}

/-- Clockwise stream pairing with an unrestricted weak H¹ velocity.
Only the scalar factor has homogeneous trace. -/
theorem stream_curl_pair {q : Scalar Ω} {w : Velocity Ω}
    (hq : q ∈ scalarFirst Ω true) (hw : w ∈ first Ω) :
    ⟪-rotation Ω (gradQ Ω q),w⟫=⟪q,curl Ω w⟫ := by
  have h := (scalar_trace hq).insert 0
  have he (i j : Fin 2) := (grad_spec hw i j).weak (trace_density Ω)
    (u := insertField Ω (0 : Fin 2) q) ⟨_,h⟩ 0
  simp only [coord_insert,if_true,grad,(vectorGradient Ω false).eval h.interior,coord_assemble] at he
  rw [inner_neg_left,component_pair,Fin.sum_univ_two,rotation_zero,rotation_one,
    inner_neg_left,curl,LinearMap.comp_apply,LinearMap.sub_apply,inner_sub_right]
  unfold grad
  rw [he 1 0,he 0 1]
  ring

/-- The scalar L² mass has two additional powers of the pitch,
in contrast to the corresponding velocity mass. -/
theorem stream_mass {q : Scalar box} (n : ℕ)
    (he : rep q =ᵐ[volume] (patchSet n).indicator ((patch n).transport alternating)) :
    ‖q‖^2=(752/25*∫ z in interior reference, alternating z^2)*pitch (n+1)^2 := by
  have h : ‖q‖^2=∫ z in patchSet n, ((patch n).transport alternating z)^2 := by
    rw [← real_inner_self_eq_norm_sq,scalar_pair,← integral_indicator
      (show MeasurableSet (patchSet n) from isOpen_interior.measurableSet)]
    apply integral_congr_ae
    filter_upwards [he] with z hz
    by_cases h : z ∈ patchSet n <;> simp [h,hz,sq]
  rw [h,patchSet,Triangle.cell_integral]
  simp_rw [Triangle.transport_map,patch,slant_jac,smul_eq_mul]
  ring

/-- A background-free patch reads the full coefficient from the
mass pairing, independently of any regularity of the limit. -/
theorem TailZero.packet_pair (hu : TailZero u) :
    ∀ᶠ n in atTop, ⟪packet n,critical u⟫=amplitude n*(83/3908520) := by
  filter_upwards [hu] with n h
  have ho : MeasurableSet (patchSet n) := isOpen_interior.measurableSet
  rw [(packet_stream n).pair ho,← packet_square n,(packet_stream n).square ho,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [critical_patch n u,h] with z hz he
  rw [hz,he,zero_add,real_inner_smul_right,real_inner_self_eq_norm_sq]

/-- No interior L² weak gradient exists. In particular higher Sobolev
membership is also excluded without a trace or interpolation hypothesis. -/
theorem no_first (hu : TailZero u) : critical u ∉ first box := by
  intro hw
  let b := (752/25*∫ z in interior reference, alternating z^2)*‖curl box (critical u)‖^2
  apply impossible_patch_bound (show (0:ℝ) < 2 by norm_num)
    (show (0:ℝ) < (83/3908520)^2 by norm_num) (b := b)
  filter_upwards [hu.packet_pair] with n hn
  obtain ⟨q,hq,he,hv⟩ := (packet_stream n).stream
  have h := abs_real_inner_le_norm q (curl box (critical u))
  rw [← stream_curl_pair hq hw,← hv,hn] at h
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,mul_pow,stream_mass n he] at h'
  rw [Real.rpow_two]
  unfold b
  linarith only [h']

end CNSAV.Experiment
