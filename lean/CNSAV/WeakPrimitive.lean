import CNSAV.ConstantInterior
import CNSAV.StreamRange

/-! Identify a local polynomial potential from a weak derivative equality. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {T : Triangle} {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {φ ψ : Plane → ℝ} {f : Plane → Plane} {r : Fin 2 → Plane → ℝ}

/-- The first component of a rotated field, with all representatives
restricted to the same full-measure set. -/
theorem rotated_rep₀ (v : Velocity Ω) :
    (fun x => rep (rotation Ω v) x 0) =ᵐ[volume] (fun x => -rep v x 1) := by
  refine (coord_rep _ _).symm.trans ?_
  rw [rotation_zero,← neg_one_smul ℝ]
  filter_upwards [rep_smul (-1) (coord Ω 1 v),coord_rep v 1] with x hx he
  rw [hx,Pi.smul_apply,he]
  simp

/-- The second component of a rotated field. -/
theorem rotated_rep₁ (v : Velocity Ω) :
    (fun x => rep (rotation Ω v) x 1) =ᵐ[volume] (fun x => rep v x 0) := by
  refine (coord_rep _ _).symm.trans ?_
  rw [rotation_one]
  exact coord_rep _ _

/-- Scalar weak derivative along an axis, with its representative
taken as the corresponding component of the vector gradient. -/
theorem weak_axis (hq : q ∈ scalarFirst Ω true) (i : Fin 2) :
    Partial univ (axis i) (rep q) (fun x => rep (gradQ Ω q) x i) := by
  have h : Partial univ (axis i) (rep q) (rep (coord Ω i (gradQ Ω q))) := scalar_trace hq i
  exact h.congr EventuallyEq.rfl (coord_rep _ _)

private theorem difference_partial (hq : q ∈ scalarFirst Ω true)
    (hf : ContDiff ℝ ∞ φ) (i : Fin 2)
    (he : (fun x => rep (gradQ Ω q) x i) =ᵐ[volume.restrict (interior T.cell)]
      (fun x => fderiv ℝ φ x (axis i))) :
    Partial (interior T.cell) (axis i) (rep q-φ) 0 := by
  have h := (weak_axis hq i).localize isOpen_interior (subset_univ _) EventuallyEq.rfl he
  intro ψ hψ
  let L := fun x => fderiv ℝ ψ x (axis i)
  have hc : Continuous L := (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have ht : HasCompactSupport L := hψ.2.1.fderiv_apply ℝ _
  have h₁ : Integrable (fun x => L x*rep q x) :=
    (rep_integrable _).locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc ht
  have h₂ : Integrable (fun x => L x*φ x) :=
    (hc.mul hf.continuous).integrable_of_hasCompactSupport ht.mul_right
  have e := (h ψ hψ).symm.trans (classical_partial hf _ ψ hψ)
  simp only [Pi.zero_apply,mul_zero,integral_zero,Pi.sub_apply,mul_sub]
  rw [integral_sub h₁ h₂,neg_inj.mp e,sub_self,neg_zero]

/-- When the weak gradient coincides with that of a polynomial on
the open triangle, the field differs from it by one cell constant. -/
theorem local_primitive (hq : q ∈ scalarFirst Ω true) (hf : FEM.Polynomial k φ)
    (he : ∀ i : Fin 2, (fun x => rep (gradQ Ω q) x i) =ᵐ[volume.restrict (interior T.cell)]
      (fun x => fderiv ℝ φ x (axis i))) :
    LocalPoly T k (rep q) := by
  obtain ⟨c,hc⟩ := weak_constant isOpen_interior T.convex.interior
    (((rep_mem q).restrict _).sub (compact_mass T.compact hf.smooth.continuous))
    (fun i => difference_partial hq hf.smooth i (he i))
  refine ⟨_,((FEM.Polynomial.constant c).mono (Nat.zero_le k)).add hf,?_⟩
  filter_upwards [hc] with x hx
  exact sub_eq_iff_eq_add.mp hx

end CNSAV.Domain
