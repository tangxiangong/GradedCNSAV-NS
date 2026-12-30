import CNSAV.CellBubble
import CNSAV.LocalStream
import CNSAV.PolynomialMoments
import CNSAV.PolynomialFields

/-! Zero-extended physical bubbles and their moments against both velocity spaces. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {U : Set Plane} {f g : Plane → Plane} {u v : Velocity Ω}

/-- Physical bubble velocity before restriction and extension by zero. -/
noncomputable def curlBubble (T : Triangle) := clockwise (T.transport alternating)

/-- Each of the three edges is a zero set of the signed bubble. -/
theorem alternating_zero : EdgeZero alternating := by
  intro i x
  fin_cases i <;> simp [alternating,lambda,slice]

/-- The uncut physical bubble is a polynomial of degree at most six. -/
theorem bubble_degree (T : Triangle) : FEM.Polynomial 6 (T.transport alternating) := by
  let T' : Triangle := ⟨T.frame.symm,-T.frame.symm T.origin⟩
  have he : T.transport alternating=alternating ∘ T'.map := by
    funext z
    change alternating (T.frame.symm (z-T.origin))=alternating (T.frame.symm z+ -T.frame.symm T.origin)
    rw [map_sub,sub_eq_add_neg]
  rw [he]
  exact alternating_poly.pull _

/-- Physical velocity has degree at most five on the patch. -/
theorem curl_degree (T : Triangle) : PolyField 5 (curlBubble T) := by
  intro i
  have h (j) := (bubble_degree T).drop (axis j) (m := 5) (le_refl _)
  fin_cases i
  · exact h 1
  · simpa [curlBubble,clockwise] using (h 0).scale (-1)

/-- The zero extension of the physical bubble is a genuine Dirichlet
stream even if an edge lies on the boundary of the polygon. -/
theorem bubble_stream (h : interior T.cell ⊆ Ω.region) :
    ∃ v : Velocity Ω, StreamDatum (interior T.cell) (T.transport alternating) (curlBubble T) v := by
  have ht := (bubble_degree T).smooth
  have hc : Continuous (nabla (T.transport alternating)) :=
    (show PolyField 5 (nabla (T.transport alternating)) from
      fun j => (bubble_degree T).drop (axis j) (le_refl _)).smooth.continuous
  exact local_stream isOpen_interior.measurableSet h
    (compact_mass T.compact ht.continuous) (compact_mass T.compact hc)
    (fun _ hp i => T.bubble_parts alternating_poly.smooth alternating_zero hp (axis i))

/-- The physical stream cancels all quadratic tests by affine pullback. -/
theorem physical_orthogonal (T : Triangle) (hp : FEM.Polynomial 2 φ) :
    (∫ z in interior T.cell, φ z*T.transport alternating z)=0 := by
  rw [T.cell_integral]
  simp_rw [T.transport_map,mul_comm _ (alternating _)]
  exact (congrArg (T.jac • ·) (bubble_orthogonal (hp.pull T))).trans (smul_zero _)

/-- Integration by parts reduces the cubic velocity test to a
quadratic stream moment in either Cartesian direction. -/
theorem derivative_orthogonal (T : Triangle) (hp : FEM.Polynomial 3 φ) (i : Fin 2) :
    (∫ z in interior T.cell, φ z*fderiv ℝ (T.transport alternating) z (axis i))=0 := by
  rw [T.bubble_parts alternating_poly.smooth alternating_zero hp.smooth,
    physical_orthogonal T (hp.drop _ (le_refl _)),neg_zero]

/-- Orthogonality to the entire vector cubic space on the patch. -/
theorem bubble_cubic (T : Triangle) (hp : PolyField 3 f) :
    (∫ z in interior T.cell, ⟪curlBubble T z,f z⟫)=0 := by
  let d (j : Fin 2) (z) := fderiv ℝ (T.transport alternating) z (axis j)
  have hi (i j : Fin 2) : IntegrableOn (fun z => f z i*d j z) (interior T.cell) :=
    ((((hp i).smooth.continuous).mul (((bubble_degree T).smooth.continuous_fderiv
      (by simp)).clm_apply continuous_const)).continuousOn.integrableOn_compact
        T.compact).mono_set interior_subset
  have he (z : Plane) : ⟪curlBubble T z,f z⟫=f z 0*d 1 z-f z 1*d 0 z := by
    simp [curlBubble,clockwise,PiLp.inner_apply,Fin.sum_univ_two,d,sub_eq_add_neg]
  simp_rw [he]
  rw [integral_sub (hi _ _) (hi _ _)]
  exact sub_eq_zero.mpr ((derivative_orthogonal T (hp 0) 1).trans
    (derivative_orthogonal T (hp 1) 0).symm)

end CNSAV.Experiment
