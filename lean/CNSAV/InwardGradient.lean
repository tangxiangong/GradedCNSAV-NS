import CNSAV.InwardTrial

/-! Weak gradient and column bounds for the interior trial. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Upper
variable {r s d M C : ℝ} {p t : Plane} {k : Plane → ℝ} {x y : Whole Plane}
variable {B : Radii Ω} {u v : Velocity Ω} {z w : Plane} {j : Fin 2}

/-- Smooth sampling produces an admissible H¹ trial without requiring
the input or its zero extension to have a derivative. -/
theorem trial_member (B : Radii Ω) (hs : s < 1) (a : Kernel k) (u : Velocity Ω) :
    trial B s a u ∈ first Ω :=
  (localize_first Ω (scaleAt_first B.center (sub_pos.mpr hs)
    (a.gradient (spread Ω Plane u)).1).1).1

private theorem components {f : Plane → Plane} (hi : u =ᵐ[area Ω] f) (i : Fin 2) :
    (fun z => f z i) =ᵐ[area Ω] rep (coord Ω i u) := by
  filter_upwards [ae_restrict_of_ae (coord_rep u i),(rep_ae u).trans hi] with z hz he
  rw [hz,he]

/-- Exact column formula, retaining the contraction factor. -/
theorem trial_derivative (B : Radii Ω) (hs : s < 1) (a : Kernel k) (u : Velocity Ω)
    (j : Fin 2) :
    derivative Ω j (trial B s a u)=(1-s) • trial B s (a.along (axis j)) u := by
  let X := spread Ω Plane u
  let f := convolve k X ∘ zoom B.center (1-s)
  have hf : ContDiff ℝ ∞ f := (a.smoothing X).comp (zoom_smooth _ _)
  have he (z : Plane) : zoom B.center (1-s) z=B.shrink s z := by
    unfold Radii.shrink zoom
    module
  have hi : trial B s a u =ᵐ[area Ω] f := by
    simp only [f,Function.comp_def,he]
    exact trial_ae B hs a u
  have hd : (1-s) • trial B s (a.along (axis j)) u =ᵐ[area Ω]
      fun z => fderiv ℝ f z (axis j) := by
    filter_upwards [Lp.coeFn_smul (1-s) (trial B s (a.along (axis j)) u),
      trial_ae B hs (a.along (axis j)) u] with z hz ht
    have h := ((a.smoothing X).differentiable (by simp) _).hasFDerivAt.comp z
      (zoom_fderiv B.center (1-s) z)
    rw [hz,Pi.smul_apply,ht,show fderiv ℝ f z=_ from h.fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
      map_smul,a.derivative,he]
  apply coord_ext
  intro i
  rw [derivative,LinearMap.comp_apply,coord_column]
  apply (grad_spec (trial_member B hs a u) i j).unique
  apply (classical_partial (O := univ) ((contDiff_piLp _).mp hf i) (axis j)).localize
    Ω.isOpen (subset_univ _) (components hi i)
  simp_rw [component_derivative hf]
  exact components hd i

private theorem inserted (j : Fin 2) (u : Velocity Ω) : ‖(injectColumn j).compLp u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(injectColumn j).coeFn_compLp u] with z hz
  rw [hz,injectColumn_norm]

/-- Sum of the two directional bounds controls the localized gradient. -/
theorem trial_gradient (B : Radii Ω) (hs : s ∈ Ioo (0:ℝ) (1/2))
    (a : Kernel k) (u : Velocity Ω) :
    ‖grad Ω (trial B s a u)‖ ≤
      ‖trial B s (a.along (axis 0)) u‖+‖trial B s (a.along (axis 1)) u‖ := by
  have h : s < 1 := by linarith [hs.2]
  have hb (j : Fin 2) : ‖(injectColumn j).compLp (column Ω j (grad Ω (trial B s a u)))‖ ≤
      ‖trial B s (a.along (axis j)) u‖ := by
    apply (inserted _ _).trans
    change ‖derivative Ω j (trial B s a u)‖ ≤ _
    rw [trial_derivative B h, norm_smul, Real.norm_of_nonneg (sub_pos.mpr h).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1.le)
  rw [← columns_sum (grad Ω (trial B s a u))]
  exact (norm_add_le _ _).trans (add_le_add (hb _) (hb _))

end Upper

end CNSAV.Domain
