import CNSAV.StokesInverse

/-! The unbounded Stokes operator on its physical graph, including the adjoint domain. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}

/-- Domain of the Stokes operator in the solenoidal mass space. -/
noncomputable def stokesDomain (Ω : Polygon) := strong Ω ⊓ free Ω

/-- The negative Stokes operator in the sign convention of the
manuscript. Only its restriction to stokesDomain is used. -/
noncomputable def stokes (Ω : Polygon) :=
  (helm Ω).toLinearMap.comp (laplace Ω)

/-- Pair the projected Laplacian with any solenoidal no-slip test. -/
theorem stokes_test (hd : TraceDensity Ω) (hu : u ∈ stokesDomain Ω)
    (hv : v ∈ dir Ω) (hf : v ∈ free Ω) :
    ⟪stokes Ω u,v⟫= -⟪grad Ω u,grad Ω v⟫ := by
  change ⟪helm Ω (laplace Ω u),v⟫=_
  rw [helm_symmetric,helm_fixed.mpr hf,laplace_parts hd hu.1 hv,inner_neg_left,neg_neg]

/-- Symmetry of the Stokes operator on its entire domain. -/
theorem stokes_symm (hd : TraceDensity Ω) (hu : u ∈ stokesDomain Ω)
    (hv : v ∈ stokesDomain Ω) : ⟪stokes Ω u,v⟫=⟪u,stokes Ω v⟫ := by
  rw [stokes_test hd hu hv.1.1 hv.2,real_inner_comm (stokes Ω v),
    stokes_test hd hv hu.1.1 hu.2,real_inner_comm]

/-- Strict negativity for nonzero fields in the domain. -/
theorem stokes_negative (hd : TraceDensity Ω) (pc : Poincare Ω A)
    (hu : u ∈ stokesDomain Ω) (hne : u ≠ 0) : ⟪stokes Ω u,u⟫ < 0 := by
  have hg : grad Ω u ≠ 0 := by
    intro h
    have h₁ := pc _ hu.1.1
    rw [h,norm_zero,mul_zero] at h₁
    exact hne (norm_le_zero_iff.mp h₁)
  rw [stokes_test hd hu hu.1.1 hu.2,real_inner_self_eq_norm_sq]
  exact neg_neg_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg))

/-- The physical stationary problem with ambient force x yields
the projected force on the strong operator graph. -/
theorem StokesRegularity.range (reg : StokesRegularity Ω A) (hd : TraceDensity Ω)
    (x : Velocity Ω) : ∃ u ∈ stokesDomain Ω, stokes Ω u=helm Ω x := by
  obtain ⟨z,hz,hs,p,hp,he,_⟩ := reg.solve hd (-x)
  have h : laplace Ω z-x=gradQ Ω p := by
    apply sub_eq_zero.mp
    apply dir_separate
    intro v hv
    have hh := he v hv
    rw [laplace_parts hd hs hv,inner_neg_left,inner_neg_left] at hh
    rw [inner_sub_left,inner_sub_left,pressure_parts hd hp.1 hv]
    linarith only [hh]
  have hg := congrArg (helm Ω) h
  rw [map_sub,helm_gradient hp.1,sub_eq_zero] at hg
  exact ⟨z,⟨hs,hz.constraint⟩,hg⟩

/-- The adjoint graph in the solenoidal mass space equals the graph
of the projected Laplacian. Surjectivity supplies the reverse inclusion. -/
theorem StokesRegularity.adjoint (reg : StokesRegularity Ω A) (hd : TraceDensity Ω)
    (hu : u ∈ free Ω) (hx : x ∈ free Ω) :
    (∀ v ∈ stokesDomain Ω, ⟪u,stokes Ω v⟫=⟪x,v⟫) ↔
      u ∈ stokesDomain Ω ∧ stokes Ω u=x := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := reg.range hd x
    rw [helm_fixed.mpr hx] at he
    obtain ⟨w,hw,hf⟩ := reg.range hd (u-z)
    rw [helm_fixed.mpr ((free Ω).sub_mem hu hz.2)] at hf
    have heq : u=z := by
      apply sub_eq_zero.mp
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      nth_rw 2 [← hf]
      rw [inner_sub_left,h _ hw,← stokes_symm hd hz hw,he,sub_self]
    exact heq.symm ▸ And.intro hz he
  · rintro ⟨hm,rfl⟩ v hv
    exact (stokes_symm hd hm hv).symm

end CNSAV.Domain
