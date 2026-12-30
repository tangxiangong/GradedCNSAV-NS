import CNSAV.FormTable

/-! Mixed matrix entries and advective forms as finite weighted sums on the true element polynomials. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter Paper
open scoped ContDiff RealInnerProductSpace Topology ENNReal

variable {Ω : Polygon} {A : ℝ} {e : Element} {l : Level Ω A e}

/-- Spatial data for real-arithmetic assembly. The rule degrees
are six for Taylor–Hood and eight for MINI. -/
structure Assembly (l : Level Ω A e) extends FormTable l where
  /-- Interior quadrature on each physical cell. -/
  rule : Rules l.triangulation (formOrder e)

/-- Choose one assembly for all steps, right sides and partitions. -/
theorem assembly_exists (l : Level Ω A e) : Nonempty (Assembly l) := by
  obtain ⟨t⟩ := table_exists l
  obtain ⟨r⟩ := rules_exist l.triangulation (formOrder e)
  exact ⟨t,r⟩

namespace Assembly
variable (a : Assembly l) (u v : l.space.pair.vel) (p : l.space.pair.pres)
    (q s : StreamSpace l)

/-- Velocity mass form. -/
noncomputable def mass := ∑ i, (a.rule i).apply (fun z => ⟪a.vel u i z,a.vel v i z⟫)

/-- Velocity stiffness form. -/
noncomputable def stiffness :=
  ∑ i, (a.rule i).apply (fun z => ⟪jacobian (a.vel u i) z,jacobian (a.vel v i) z⟫)

/-- Discrete divergence tested against a pressure. -/
noncomputable def divergenceEntry :=
  ∑ i, (a.rule i).apply (fun z => a.pres p i z*divPoint (a.vel u i) z)

/-- Raw convection with advecting velocity supplied by the scalar stream. -/
noncomputable def transport := ∑ i, (a.rule i).apply (fun z =>
  ⟪multiply (a.curl q i z) (jacobian (a.vel u i) z),a.vel v i z⟫)

/-- Right side for the scalar stream projection. -/
noncomputable def streamLoad :=
  ∑ i, (a.rule i).apply (fun z => ⟪a.curl q i z,a.vel v i z⟫)

/-- The single scalar projection matrix. -/
noncomputable def poisson :=
  ∑ i, (a.rule i).apply (fun z => ⟪a.curl q i z,a.curl s i z⟫)

/-- Exact identities for every entry of the finite matrices and
the convection tensor before antisymmetrization. -/
theorem entries :
    a.mass u v=⟪(u : Velocity Ω),(v : Velocity Ω)⟫ ∧
    a.stiffness u v=⟪grad Ω u,grad Ω v⟫ ∧
    a.divergenceEntry u p=⟪(p : Scalar Ω),divergence Ω u⟫ ∧
    a.transport u v q=⟪advect Ω (rotation Ω (gradQ Ω q)) u,(v : Velocity Ω)⟫ ∧
    a.streamLoad v q=⟪rotation Ω (gradQ Ω q),(v : Velocity Ω)⟫ ∧
    a.poisson q s=⟪gradQ Ω q,gradQ Ω s⟫ := by
  have hs (q : StreamSpace l) : Values l.triangulation (l.flux (rotation Ω (gradQ Ω q))) 1
      (a.curl q) := by rw [fixes_stream l q]; exact a.stream q
  have h := discrete_forms (l := l) (P := p) a.rule u.prop v.prop _ _
    (a.velocity u) (a.velocity v) (a.pressure p) (hs q) (hs s)
  rw [fixes_stream l q,fixes_stream l s,rotation_inner] at h
  exact h

end Assembly

end CNSAV.Experiment
