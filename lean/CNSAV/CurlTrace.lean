import CNSAV.StreamValues

/-! The orientation-corrected normal component of a polynomial curl is its tangential stream derivative. -/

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
namespace Conforming
open Domain.Mixed
variable {l : Level Ω A e} {a₁ : Fin 2}

open Domain.Raviart
variable {Y : Fin n → Plane → Plane} {P : Fin n → Plane → ℝ}
    {o o' : Fin n × Fin 3} {l₁ : Fin 3}

/-- Quarter turn with the same sign as the mass-space stream operator. -/
noncomputable def curlField (φ : Plane → ℝ) (x : Plane) : Plane :=
  !₂[-fderiv ℝ φ x (axis 1),fderiv ℝ φ x (axis 0)]

/-- The curl of a quadratic is affine on the physical plane. -/
theorem curl_poly (hp : FEM.Polynomial 2 φ) : PolyField 1 (curlField φ) := by
  intro i
  fin_cases i
  · simpa [curlField] using (hp.drop (axis 1) (m := 1) (le_refl _)).scale (-1)
  · exact hp.drop (axis 0) (le_refl _)

/-- The classical polynomial curl represents the physical rotated
weak derivative on every open cell. -/
theorem curl_rep (hq : QuadraticStream mesh q)
    (hp : FEM.Polynomial 2 φ)
    (he : rep q =ᵐ[volume.restrict (interior T.cell)] φ) :
    rep (rotation Ω (gradQ Ω q)) =ᵐ[volume.restrict (interior T.cell)] curlField φ := by
  have hd (j : Fin 2) := (weak_axis hq.1 j).local_eq (coord_integrable _ _) isOpen_interior
    (subset_univ _) hp.smooth he
  filter_upwards [hd 0,hd 1,ae_restrict_of_ae (rotated_rep₀ (gradQ Ω q)),
    ae_restrict_of_ae (rotated_rep₁ (gradQ Ω q))] with x h₀ h₁ he₀ he₁
  ext j
  fin_cases j
  · exact he₀.trans (congrArg Neg.neg h₁)
  · exact he₁.trans h₀

/-- Outward normal component, with the sign fixed by the orientation
of the physical frame. -/
theorem normal_derivative (T : Triangle) (l : Fin 3) (φ : Plane → ℝ) (x : Plane) :
    ⟪curlField φ x,T.normal l⟫=
      -(if T.frame.toContinuousLinearMap.det<0 then (-1:ℝ) else 1)*
        fderiv ℝ φ x (T.edge l) := by
  rw [Triangle.normal,real_inner_smul_right,scalar_direction]
  split <;> simp [PiLp.inner_apply,Fin.sum_univ_two,curlField,axis]

/-- Ordinary line derivative at every edge parameter. -/
theorem tangent_derivative (T : Triangle) (l : Fin 3) (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
    HasDerivAt (φ ∘ T.point l) (fderiv ℝ φ (T.point l s) (T.edge l)) s := by
  have hd : HasDerivAt (T.point l) (T.edge l) s := by
    change HasDerivAt (fun t : ℝ => T.map (side l).1+t • T.edge l) _ _
    simpa using ((hasDerivAt_id' s).smul_const (T.edge l)).const_add (T.map (side l).1)
  exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd

end Conforming

end CNSAV.Domain
