import CNSAV.FormValues

/-! Degree-six and degree-eight quadrature for both mixed spaces, including the RT projection. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {U : Set Plane} {f g : Plane → Plane} {u v : Velocity Ω}
variable {A H : ℝ} {mesh : Triangulation Ω n H A}
    {p : Fin n → Plane → Plane} {e : Element}
variable {l : Level Ω A e} {w : Velocity Ω} {P : Scalar Ω} {b : Plane → Plane}
variable {F G B : Fin l.count → Plane → Plane} {R : Fin l.count → Plane → ℝ}

/-- The scalar divergence form for the same pieces used in the stiffness integral. -/
theorem Values.pressure (hf : Values l.triangulation u (velocityOrder e) F)
    (hr : ∀ i, FEM.Polynomial 1 (R i) ∧
      rep P =ᵐ[volume.restrict (interior (l.triangulation.elem i).cell)] R i)
    (hu : u ∈ first Ω) (q : ∀ i, Quadrature (l.triangulation.elem i) (formOrder e)) :
    (∑ i, (q i).apply (fun z => R i z*divPoint (F i) z))=⟪P,divergence Ω u⟫ := by
  have h (i : Fin l.count) : OpenPoly (l.triangulation.elem i) (formOrder e)
      (fun z => ⟪R i z,divPoint (F i) z⟫) := by
    have hg := jacobian_degree (hf i).1
    simp only [RCLike.inner_apply',conj_trivial]
    exact (((hr i).1.mul ((hg (0,0)).add (hg (1,1)))).mono
      (by cases e <;> decide : 1+velocityOrder e ≤ formOrder e)).openPoly _
  simpa only [RCLike.inner_apply',conj_trivial] using
    assemble_inner q (fun i => (hr i).2)
      (fun i => divergence_cell ((hf.gradient hu i).2)) h

/-- Every term in the velocity, pressure and SAV equations is
integrated exactly on its own level by any interior rule of the stated order.
The last identity tests the RT projection in its mass space. -/
theorem discrete_forms (q : ∀ i, Quadrature (l.triangulation.elem i) (formOrder e))
    (hu : u ∈ l.space.pair.vel) (hv : v ∈ l.space.pair.vel)
    (w y : Velocity Ω) (hf : Values l.triangulation u (velocityOrder e) F)
    (hg : Values l.triangulation v (velocityOrder e) G)
    (hr : ∀ i, FEM.Polynomial 1 (R i) ∧
      rep P =ᵐ[volume.restrict (interior (l.triangulation.elem i).cell)] R i)
    (hb : Values l.triangulation (l.flux w) 1 B)
    {D : Fin l.count → Plane → Plane} (hd : Values l.triangulation (l.flux y) 1 D) :
    (∑ i, (q i).apply (fun z => ⟪F i z,G i z⟫))=⟪u,v⟫ ∧
    (∑ i, (q i).apply (fun z => ⟪jacobian (F i) z,jacobian (G i) z⟫))=⟪grad Ω u,grad Ω v⟫ ∧
    (∑ i, (q i).apply (fun z => R i z*divPoint (F i) z))=⟪P,divergence Ω u⟫ ∧
    (∑ i, (q i).apply (fun z => ⟪multiply (B i z) (jacobian (F i) z),G i z⟫))=
      ⟪advect Ω (l.flux w) u,v⟫ ∧
    (∑ i, (q i).apply (fun z => ⟪B i z,G i z⟫))=⟪l.flux w,v⟫ ∧
    (∑ i, (q i).apply (fun z => ⟪B i z,D i z⟫))=⟪l.flux w,l.flux y⟫ := by
  have hu' := dir_first Ω (l.space.pair.dir hu)
  have hv' := dir_first Ω (l.space.pair.dir hv)
  have h : velocityOrder e+velocityOrder e ≤ formOrder e := by cases e <;> decide
  exact ⟨hf.integral hg q h,(hf.gradient hu').integral (hg.gradient hv') q h,
    hf.pressure hr hu' q,(hf.transport hb hu').integral hg q (by cases e <;> decide),
    hb.integral hg q (by cases e <;> decide),hb.integral hd q (by cases e <;> decide)⟩

end CNSAV.Experiment
