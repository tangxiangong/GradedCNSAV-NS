import CNSAV.ClosedGradients
import CNSAV.CompactApproximation

/-! Translation by more than the diameter gives a Dirichlet Poincaré bound in both mass spaces. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}

/-- A sufficiently long translate of a zero extension vanishes on the
whole physical polygon. -/
theorem displaced (hd : diam Ω.region < ‖z‖) (u : Velocity Ω) :
    localize Ω Plane (shift Plane z (spread Ω Plane u))=0 := by
  apply Lp.ext
  filter_upwards [localize_ae Ω (shift Plane z (spread Ω Plane u)),
    ae_restrict_of_ae (shift_rep z (spread_ae u)),
    ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet,
    Lp.coeFn_zero (μ := area Ω) (p := 2) (E := Plane)] with x hx he hm hz
  have ht : x+z ∉ Ω.region := by
    intro h
    have h₁ := dist_le_diam_of_mem Ω.bounded h hm
    rw [dist_eq_norm,add_sub_cancel_left] at h₁
    exact hd.not_ge h₁
  rw [hx,he,rep,indicator_of_notMem ht,hz]
  rfl

/-- Dirichlet coercivity for vector fields without any elliptic regularity input. -/
theorem velocity_poincare (Ω : Polygon) : Poincare Ω (1+diam Ω.region) := by
  intro u hu
  let z := (1+diam Ω.region) • axis 0
  have hn : ‖z‖=1+diam Ω.region := by
    have h := diam_nonneg (s := Ω.region)
    rw [show z=(1+diam Ω.region) • axis 0 from rfl,norm_smul,
      Real.norm_of_nonneg (by positivity)]
    simp [axis]
  have h := shift_bound first_core (spread_first hu).1 z
  have hg : wholeGradient (spread Ω Plane u)=spread Ω Tensor (grad Ω u) :=
    whole_graph.eval (spread_gradient hu)
  have hi := (localize_le Ω _).trans h
  have hd : diam Ω.region < ‖z‖ := by rw [hn]; linarith
  rw [map_sub,localize_spread,displaced hd,sub_zero,hn,hg,LinearIsometry.norm_map] at hi
  exact hi

/-- The same geometric constant works for scalars by inclusion
in the first component, preserving both norms. -/
theorem scalar_poincare (hp : p ∈ scalarFirst Ω true) :
    ‖p‖ ≤ (1+diam Ω.region)*‖gradQ Ω p‖ := by
  let w := insertField Ω (0 : Fin 2) p
  have hw : w ∈ dir Ω := ⟨_,(scalar_trace hp).insert 0⟩
  have hg : ‖grad Ω w‖=‖gradQ Ω p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [(gradient_rows hw).2]
    simp [w,Fin.sum_univ_two,coord_insert]
  have h : ‖p‖ ≤ ‖w‖ := by
    simpa [w,coord_insert] using coord_mass w 0
  exact h.trans ((velocity_poincare Ω w hw).trans_eq (by rw [hg]))

end CNSAV.Domain
