import CNSAV.Rotation
import CNSAV.StreamProfile

/-! The weak boundary condition for a rotated Sobolev gradient. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}

/-- Equality of the mixed derivatives as elements of the mass space. -/
theorem Test.mixed (hφ : Test Ω φ) (i j : Fin 2) :
    ((hφ.along (axis i)).along (axis j)).mass=
      ((hφ.along (axis j)).along (axis i)).mass := by
  apply Lp.ext
  refine ((hφ.along _).along _).mass_ae.trans (EventuallyEq.trans ?_
    ((hφ.along _).along _).mass_ae.symm)
  exact Eventually.of_forall (fun x => mixed_symmetric hφ.smooth x _ _)

/-- For a smooth compact field, pair either of two gradient
components against the other derivative of a scalar H¹ test. -/
theorem cross_core (hu : u ∈ core Ω Plane) (hq : q ∈ scalarFirst Ω false)
    (i j k : Fin 2) : ⟪coord Ω (i,j) (grad Ω u),coord Ω k (gradQ Ω q)⟫=
      ⟪coord Ω (i,k) (grad Ω u),coord Ω j (gradQ Ω q)⟫ := by
  obtain ⟨f,hf,rfl⟩ := core_rep hu
  have h : ScalarGrad false q (gradQ Ω q) := (scalarGradient Ω false).spec hq
  rw [hf.entry,hf.entry,(h k).parts,(h j).parts,(hf.linear (EuclideanSpace.proj i)).mixed j k]

/-- By trace density the mixed pairing holds for every no-slip field. -/
theorem cross_dir (hd : TraceDensity Ω) (hu : u ∈ dir Ω) (hq : q ∈ scalarFirst Ω false)
    (i j k : Fin 2) : ⟪coord Ω (i,j) (grad Ω u),coord Ω k (gradQ Ω q)⟫=
      ⟪coord Ω (i,k) (grad Ω u),coord Ω j (gradQ Ω q)⟫ := by
  obtain ⟨a,ha,_,h⟩ := hd u hu
  refine tendsto_nhds_unique ((coord_limit (i,j) h).inner tendsto_const_nhds)
    (((coord_limit (i,k) h).inner tendsto_const_nhds).congr ?_)
  exact fun n => cross_core (ha n) hq i k j

/-- A rotated scalar gradient has zero weak normal flux and zero
divergence if the scalar has zero trace. The test scalar is unrestricted. -/
theorem rotated_free (hd : TraceDensity Ω) (hq : q ∈ scalarFirst Ω true) :
    rotation Ω (gradQ Ω q) ∈ free Ω := by
  apply free_iff.mpr
  intro ψ hψ
  have hu := (scalar_trace hq).insert 0
  have h := cross_dir hd (u := insertField Ω (0 : Fin 2) q) ⟨_,hu⟩ hψ 0 1 0
  rw [component_pair,Fin.sum_univ_two,rotation_zero,rotation_one,inner_neg_left,
    neg_add_eq_zero]
  rw [grad,(vectorGradient Ω false).eval hu.interior,coord_assemble,coord_assemble] at h
  exact h

end CNSAV.Domain
