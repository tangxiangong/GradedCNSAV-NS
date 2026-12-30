import CNSAV.BoundaryLimit

/-! The divergence theorem for a continuous closed-cell representative with square-integrable weak divergence. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Whole E} {p : Plane → E} {s r : ℕ → ℝ} {c x : Plane}
variable {T : Triangle} {f : Plane → Plane} {δ k : Plane → ℝ}
    {K O : Set Plane} {R a b : ℝ} {u v z : Plane} {F : Whole Plane} {D : Whole ℝ}

/-- No information outside the test domain enters the weak divergence. -/
theorem divIn_iff_inside :
    DivIn O f δ ↔ ∀ φ, TestOn O φ →
      (∫ x in O, φ x*δ x)= -(∫ x in O, ⟪nabla φ x,f x⟫) := by
  unfold DivIn
  apply forall_congr'
  intro φ
  apply forall_congr'
  intro ht
  have h₁ : (∫ x in O, φ x*δ x)=∫ x, φ x*δ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@ht.2.2 x) hx),zero_mul]
  have h₂ : (∫ x in O, ⟪nabla φ x,f x⟫)=∫ x, ⟪nabla φ x,f x⟫ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have hz : fderiv ℝ φ x=0 := by
        by_contra hn
        exact hx (ht.2.2 (support_fderiv_subset ℝ hn))
      have ha : nabla φ x=0 := by ext i; simp [hz]
      rw [ha,inner_zero_left]
  rw [h₁,h₂]

/-- Extend each local L² field by zero and then pass to the limit in
the closed-cell approximation. -/
theorem continuous_flux (hf : ContinuousOn f T.cell)
    (hm : MemLp f 2 (volume.restrict (interior T.cell)))
    (hd : MemLp δ 2 (volume.restrict (interior T.cell)))
    (h : DivIn (interior T.cell) f δ) :
    (∫ x in interior T.cell, δ x)=∑ j, edgeFlux T f j := by
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Plane → E}
      (hg : MemLp g 2 (volume.restrict (interior T.cell))) :
      ∃ G : Whole E, G =ᵐ[volume.restrict (interior T.cell)] g := by
    have ho := isOpen_interior (s := T.cell) |>.measurableSet
    have hv := (memLp_indicator_iff_restrict ho).mpr hg
    exact ⟨hv.toLp _,EventuallyEq.trans (ae_restrict_of_ae hv.coeFn_toLp) (indicator_ae_eq_restrict ho)⟩
  obtain ⟨F,hF⟩ := lift hm
  obtain ⟨D,hD⟩ := lift hd
  refine (integral_congr_ae hD.symm).trans (InteriorZoom.flux hf hF ?_)
  apply divIn_iff_inside.mpr
  intro φ ht
  rw [← divIn_iff_inside.mp (h.congr isOpen_interior hF.symm) _ ht]
  exact integral_congr_ae (hD.mono fun _ he => congrArg (_*·) he)

end CNSAV.Domain
