import CNSAV.ShrunkSupport

/-! Whole-plane convergence of inward pullbacks in mass and in the no-slip energy space. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- The gradient of the pullback, including the factor from the chain
rule, converges to the interior gradient of a no-slip field. -/
theorem pull_grad_limit (B : Radii Ω) (hu : u ∈ dir Ω) :
    Tendsto (fun d => localize Ω Tensor
      (wholeGradient (scaleAt B.center (1-d)⁻¹ Plane (spread Ω Plane u))))
      (𝓝[>] 0) (𝓝 (grad Ω u)) := by
  have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun d : ℝ => (1-d)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa only [sub_zero,inv_one] using (tendsto_const_nhds (x := (1:ℝ)) |>.sub hi).inv₀
      (by norm_num)
  have he : wholeGradient (spread Ω Plane u)=spread Ω Tensor (grad Ω u) :=
    whole_graph.eval (spread_gradient hu)
  have h := ht.smul (tensor_limit B (wholeGradient (spread Ω Plane u)))
  rw [one_smul,he,localize_spread] at h
  apply h.congr'
  filter_upwards [inward_eventually] with d hd
  have hp := inv_pos.mpr (show 0 < 1-d by linarith [hd.2])
  rw [(scaleAt_first B.center hp (spread_first hu).1).2,he,map_smul]

/-- Strong convergence of the contracted zero extension on the
entire plane, with only the mass assumption on the velocity. -/
theorem whole_pull_limit (B : Radii Ω) (u : Velocity Ω) :
    Tendsto (fun d => scaleAt B.center (1-d)⁻¹ Plane (spread Ω Plane u))
      (𝓝[>] 0) (𝓝 (spread Ω Plane u)) := by
  apply pull_spread_limit B
  simpa only [localize_spread] using pull_limit B (spread Ω Plane u)

/-- The gradient of the whole-plane pullback converges in mass.
The gradient has no additional trace or derivative hypothesis. -/
theorem whole_pull_gradient (B : Radii Ω) (hu : u ∈ dir Ω) :
    Tendsto (fun d => wholeGradient (scaleAt B.center (1-d)⁻¹ Plane (spread Ω Plane u)))
      (𝓝[>] 0) (𝓝 (spread Ω Tensor (grad Ω u))) := by
  apply (((spread Ω Tensor).continuous.tendsto _).comp (pull_grad_limit B hu)).congr'
  filter_upwards [inward_eventually] with d hd
  have hp : 0 < 1-d := by linarith [hd.2]
  have he : wholeGradient (spread Ω Plane u)=spread Ω Tensor (grad Ω u) :=
    whole_graph.eval (spread_gradient hu)
  simp only [Function.comp_apply,(scaleAt_first B.center (inv_pos.mpr hp)
    (spread_first hu).1).2,he,map_smul]
  exact congrArg ((1-d)⁻¹ • ·) (recover_pull B hd (grad Ω u))

end CNSAV.Domain
