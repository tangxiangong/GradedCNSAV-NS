import CNSAV.Directional
import CNSAV.MassVariance

/-! The unrestricted weak pressure gradient as a dual-valued mass field, with its exact norm. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {i : Fin n} {ψ : Plane → ℝ}
    {X : Whole ℝ} {G : Whole (Plane →L[ℝ] ℝ)}
namespace AffinePressure

/-- Cartesian duality in the scalar differential, oriented so
that the direction is the argument of the resulting functional. -/
noncomputable def covector : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ Plane).toContinuousLinearEquiv.toContinuousLinearMap

/-- The action of a pressure gradient on a direction. -/
theorem pairing (v x : Plane) : covector v x=x 0*v 0+x 1*v 1 := by
  change ⟪v,x⟫=_
  simp [PiLp.inner_apply,Fin.sum_univ_two]

/-- Duality preserves the Euclidean norm exactly. -/
theorem covector_norm (x : Plane) : ‖covector x‖=‖x‖ :=
  (InnerProductSpace.toDual ℝ Plane).norm_map _

/-- Full directional weak derivative of a first-order scalar,
using compact tests in the polygon with no condition on its trace. -/
theorem differential (hp : p ∈ scalarFirst Ω false) :
    WeakDerivative Ω.region (rep p) (fun z => covector (rep (gradQ Ω p) z)) := by
  apply weak_iff.mpr
  intro φ ht x
  let a (j : Fin 2) (z : Plane) := φ z*rep (gradQ Ω p) z j
  let b (j : Fin 2) (z : Plane) := fderiv ℝ φ z (axis j)*rep p z
  have ha (j) : Integrable (a j) :=
    (coord_integrable _ _).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      ht.1.continuous ht.2.1
  have hb (j) : Integrable (b j) :=
    (rep_integrable _).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      ((ht.1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (ht.2.1.fderiv_apply ℝ _)
  have he (j) : (∫ z, a j z)= -(∫ z, b j z) := by
    have hh : Partial Ω.region (axis j) (rep p) (rep (coord Ω j (gradQ Ω p))) :=
      (scalarGradient Ω false).spec hp j
    exact hh.congr EventuallyEq.rfl (coord_rep _ _) _ ht
  have hl (z) : φ z*covector (rep (gradQ Ω p) z) x=x 0*a 0 z+x 1*a 1 z := by
    rw [pairing]; unfold a; ring
  have hr (z) : fderiv ℝ φ z x*rep p z=x 0*b 0 z+x 1*b 1 z := by
    rw [scalar_direction]; unfold b; ring
  simp only [smul_eq_mul,hl,hr]
  rw [integrate_two _ _ _ _ (ha _) (ha _),integrate_two _ _ _ _ (hb _) (hb _),he,he]
  ring

/-- Mass representative of the differential in the ambient plane. -/
noncomputable def slope (p : Scalar Ω) := covector.compLp (spread Ω Plane (gradQ Ω p))

/-- The chosen ambient representative is the zero extension of the physical gradient. -/
theorem slope_ae (p : Scalar Ω) :
    slope p =ᵐ[volume] (fun z => covector (rep (gradQ Ω p) z)) :=
  EventuallyEq.trans (covector.coeFn_compLp (spread Ω Plane (gradQ Ω p))) ((spread_ae (gradQ Ω p)).mono fun _ h => congrArg covector h)

/-- No amplification in the scalar gradient representation. -/
theorem slope_norm (p : Scalar Ω) : ‖slope p‖=‖gradQ Ω p‖ := by
  rw [← (spread Ω Plane).norm_map (gradQ Ω p)]
  have he := covector.coeFn_compLp (spread Ω Plane (gradQ Ω p))
  apply le_antisymm <;> apply Lp.norm_le_norm_of_ae_le <;>
    filter_upwards [he] with z hz <;> simp only [slope,hz,covector_norm,le_refl]

/-- The zero representatives are differentiated only inside Ω. -/
theorem slope_weak (hp : p ∈ scalarFirst Ω false) :
    WeakDerivative Ω.region (spread Ω ℝ p) (slope p) :=
  (differential hp).congr (ae_restrict_of_ae (spread_ae _).symm)
    (ae_restrict_of_ae (slope_ae _).symm)

end AffinePressure

end CNSAV.Domain
