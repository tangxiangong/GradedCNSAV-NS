import CNSAV.QuadraticStream
import CNSAV.ActualFields

/-! A single scalar stiffness operator suffices for all solenoidal RT₁ projections. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {T : Triangle} {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {φ ψ : Plane → ℝ} {f : Plane → Plane} {r : Fin 2 → Plane → ℝ}

/-- Rotation preserves the physical L² mass pairing. -/
theorem rotation_inner (u v : Velocity Ω) :
    ⟪rotation Ω u,rotation Ω v⟫=⟪u,v⟫ := by
  rw [component_pair,component_pair,Fin.sum_univ_two,Fin.sum_univ_two,
    rotation_zero,rotation_zero,rotation_one,rotation_one,inner_neg_left,
    inner_neg_right,neg_neg,add_comm]

/-- For any ambient datum `x`, the unique conforming quadratic
solution of the scalar stiffness equations gives the RT projection
by a fixed quarter turn of its gradient. -/
theorem projection_poisson {D : Velocity Ω →L[ℝ] Velocity Ω}
    (rt : RTProjection (coords Ω) mesh (helm Ω) D) (x : Velocity Ω) :
    ∃ q, (QuadraticStream mesh q ∧
        ∀ z, QuadraticStream mesh z → ⟪gradQ Ω q,gradQ Ω z⟫=⟪x,rotation Ω (gradQ Ω z)⟫) ∧
      rotation Ω (gradQ Ω q)=D x ∧
      ∀ y, QuadraticStream mesh y →
        (∀ z, QuadraticStream mesh z → ⟪gradQ Ω y,gradQ Ω z⟫=⟪x,rotation Ω (gradQ Ω z)⟫) →
        y=q := by
  obtain ⟨q,⟨hq,he⟩,_⟩ := (rt_stream_iff (v := D x) (mesh := mesh)).mp
    ⟨rt.localShape x,helm_fixed.mp (rt.solenoidal x)⟩
  have h (z) (hz : QuadraticStream mesh z) :
      ⟪gradQ Ω q,gradQ Ω z⟫=⟪x,rotation Ω (gradQ Ω z)⟫ := by
    have ho := rt.test x _ hz.rt.1 (helm_fixed.mpr hz.rt.2)
    rw [inner_sub_left,← he,rotation_inner,sub_eq_zero] at ho
    exact ho.symm
  refine ⟨q,⟨hq,h⟩,he,?_⟩
  intro y hy ho
  have hz : ⟪gradQ Ω (y-q),gradQ Ω (y-q)⟫=0 := by
    rw [map_sub,inner_sub_right,inner_sub_left,inner_sub_left,ho _ hy,ho _ hq,
      h _ hy,h _ hq,sub_self,sub_self,sub_self]
  have ha := scalar_poincare ((scalarFirst Ω true).sub_mem hy.1 hq.1)
  rw [inner_self_eq_zero.mp hz,norm_zero,mul_zero] at ha
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ha)

end CNSAV.Domain
