import CNSAV.AffineGradient
import CNSAV.BoundedSlope
import CNSAV.TriangleDomain

/-! The H¹ condition on a finite piecewise affine pressure forces equality at all common vertices without an a priori continuous representative. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
    {X : Whole ℝ} {G : Whole (Plane →L[ℝ] ℝ)}
namespace Mixed

/-- Continuous scalar inequalities on an open triangle extend from
almost every point to every point of its closure. -/
theorem on_closed (hφ : Continuous φ) (hψ : Continuous ψ)
    (he : ∀ᵐ x ∂volume.restrict (interior T.cell), φ x ≤ ψ x) (hx : x ∈ T.cell) :
    φ x ≤ ψ x := by
  have hl : interior T.cell ⊆ {x | φ x ≤ ψ x} := by
    intro y hy
    have hm : (fun z => min (φ z) (ψ z)) =ᵐ[volume.restrict (interior T.cell)] φ :=
      he.mono fun _ hz => min_eq_left hz
    exact min_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq hm isOpen_interior
      (hφ.min hψ).continuousOn hφ.continuousOn hy)
  rw [← T.closure_inside] at hx
  exact closure_minimal hl (isClosed_le hφ hψ) hx

/-- The affine pieces coincide even at a common vertex. Pass the
almost everywhere Lipschitz inequality to the closed cells one at a time. -/
theorem agrees (hq : AffineScalar mesh q)
    (hi : LocalData mesh q i g a) (hj : LocalData mesh q j b d)
    (hx : x ∈ (mesh.elem i).cell) (hy : x ∈ (mesh.elem j).cell) :
    ⟪g,x⟫+a=⟪b,x⟫+d := by
  obtain ⟨C,hc,hg⟩ := slope_bound hq
  obtain ⟨S,hs,hl⟩ := full_lipschitz (AffinePressure.slope_weak hq.1) hc hg
  have hi' : ∀ᵐ y ∂volume.restrict (interior (mesh.elem i).cell),
      ‖(⟪g,y⟫+a)-(⟪b,x⟫+d)‖ ≤ C*‖y-x‖ := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,hi.formula,
      ae_restrict_of_ae (spread_ae q),ae_restrict_of_ae hs] with y hm he hv hy'
    apply on_closed (φ := fun z => ‖(⟪g,y⟫+a)-(⟪b,z⟫+d)‖)
      (ψ := fun z => C*‖y-z‖) (by fun_prop) (by fun_prop) _ hy
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,hj.formula,
      ae_restrict_of_ae (spread_ae q),ae_restrict_of_ae hs] with z hm' he' hv' hz
    rw [← he,← he',← hv,← hv']
    exact hl y (mesh.inside i hm) hy' z (mesh.inside j hm') hz
  have hh := on_closed (φ := fun y => ‖(⟪g,y⟫+a)-(⟪b,x⟫+d)‖) (ψ := fun y => C*‖y-x‖)
    (by fun_prop) (by fun_prop) hi' hx
  dsimp only at hh
  rw [sub_self,norm_zero,mul_zero,norm_le_zero_iff,sub_eq_zero] at hh
  exact hh

/-- A single pressure value at every geometric node, together with
the actual constant mass gradient and its edge-increment formula. -/
theorem continuous_data (hq : AffineScalar mesh q) :
    ∃ (F : Plane → ℝ) (G : Fin n → Plane), ∀ i,
      rep (gradQ Ω q) =ᵐ[volume.restrict (interior (mesh.elem i).cell)] (fun _ => G i) ∧
      ∀ x ∈ (mesh.elem i).cell, ∀ y ∈ (mesh.elem i).cell, F x-F y=⟪G i,x-y⟫ := by
  classical
  choose g a h using local_data hq
  let F := fun x => if h : ∃ i, x ∈ (mesh.elem i).cell then ⟪g h.choose,x⟫+a h.choose else 0
  refine ⟨F,g,fun i => ⟨(h i).gradient,?_⟩⟩
  have he (x) (hx : x ∈ (mesh.elem i).cell) : F x=⟪g i,x⟫+a i := by
    have ho : ∃ j, x ∈ (mesh.elem j).cell := ⟨i,hx⟩
    rw [show F x=_ from dif_pos ho]
    exact agrees hq (h _) (h i) ho.choose_spec hx
  intro x hx y hy
  rw [he _ hx,he _ hy,inner_sub_right,add_sub_add_right_eq_sub]

end Mixed

end CNSAV.Domain
