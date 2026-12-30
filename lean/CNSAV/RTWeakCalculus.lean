import CNSAV.CellCenter
import CNSAV.SmoothPiece
import CNSAV.TriangleDomain

/-! Physical weak derivatives under affine subtraction and changes of vector frame. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e : Fin 3 → ℝ × ℝ} {L : Plane →L[ℝ] Plane}
variable {F : Whole Plane} {G : Whole (Plane →L[ℝ] Plane)} {B : Radii simplex}
    {P Q : Plane → Plane →L[ℝ] Plane}

/-- Cell integrability of the derivative tested against one scalar and one direction. -/
theorem derivative_test (hm : MemLp P 2 (volume.restrict (interior T.cell)))
    (ht : TestOn (interior T.cell) φ) (v : Plane) :
    IntegrableOn (fun x => φ x • P x v) (interior T.cell) := by
  have hi : Integrable P (area T.domain) :=
    MemLp.integrable (μ := area T.domain) (q := 2) (by norm_num) hm
  have he : Integrable (fun x => P x v) (area T.domain) :=
    (ContinuousLinearMap.apply ℝ Plane v).integrable_comp hi
  exact he.locallyIntegrable.integrable_smul_left_of_hasCompactSupport ht.1.continuous ht.2.1

/-- The weak derivative transforms in the range by postcomposition
with the same fixed linear transformation as the continuous data. -/
theorem range_map (hf : Continuous f) (hm : MemLp P 2 (volume.restrict (interior T.cell)))
    (hw : WeakDerivative (interior T.cell) f P) (L : Plane →L[ℝ] Plane) :
    WeakDerivative (interior T.cell) (fun x => L (f x)) (fun x => L.comp (P x)) := by
  intro φ ht v
  have hi := derivative_test hm ht v
  have hc := ((ht.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))).smul hf
  have hj := (hc.continuousOn.integrableOn_compact
    (μ := volume) T.compact).mono_set interior_subset
  have he := congrArg L (hw φ ht v)
  rw [map_neg,← L.integral_comp_comm hi,← L.integral_comp_comm hj] at he
  simp only [map_smul] at he
  exact he

/-- Subtracting a physical affine function subtracts its linear part from
the weak derivative. An affine function need not vanish on the boundary. -/
theorem subtract_affine (hf : Continuous f) (hm : MemLp P 2 (volume.restrict (interior T.cell)))
    (hw : WeakDerivative (interior T.cell) f P) (w : Plane) (L : Plane →L[ℝ] Plane) :
    WeakDerivative (interior T.cell) (fun x => f x-(w+L x)) (fun x => P x-L) := by
  let g := fun x => w+L x
  have hg : ContDiff ℝ ∞ g := contDiff_const.add L.contDiff
  have he : WeakDerivative (interior T.cell) g (fun _ => L) := by
    have h := smooth_weak (O := interior T.cell) hg
    have e : fderiv ℝ g=fun _ => L := by funext x; simp [g]
    rwa [e] at h
  intro φ ht v
  have hi := derivative_test hm ht v
  have hb := (ht.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v))
  have hj {u : Plane → Plane} (hu : Continuous u) : IntegrableOn u (interior T.cell) :=
    (hu.continuousOn.integrableOn_compact T.compact).mono_set interior_subset
  simp only [ContinuousLinearMap.sub_apply,smul_sub]
  rw [integral_sub hi (hj (ht.1.continuous.smul continuous_const)),hw φ ht v,he φ ht v,
    integral_sub (hj (hb.smul hf)) (hj (hb.smul hg.continuous)),neg_sub_neg,neg_sub]

end Raviart

end CNSAV.Domain
