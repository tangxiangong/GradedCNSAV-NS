import CNSAV.MassProjection
import CNSAV.Reference

/-! The Duhamel comparison in weak form. Each nonlinear equation is
tested against its own backward Stokes trajectory. The two orthogonal
projections need not coincide even on solenoidal initial data. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t a s T C h : ℝ}
open Paper

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}

/-- Inverse formulation of a projected evolution with a mass-space
forcing F. Its initial condition uses the same ambient datum for both
the continuous and the discrete flow. -/
structure Motion (K P : W →L[ℝ] W) (x : W) (T : ℝ) (u F : ℝ → W) : Prop where
  /-- Continuity up to the initial time. -/
  cont : ContinuousOn u (Icc 0 T)
  /-- Orthogonal initial projection. -/
  initial : u 0=P x
  /-- Each velocity belongs to the projected subspace. -/
  range : ∀ t ∈ Ioc 0 T, P (u t)=u t
  /-- Strong interior equation tested by the inverse Stokes operator. -/
  equation : ∀ s ∈ Ioo 0 T, ∃ v : W, HasDerivAt u v s ∧ K (v+F s)= -u s

variable {x : W} {u v F G : ℝ → W}

/-- The finite-dimensional equation implies the same inverse identity
as the continuous projected equation. The load is the actual unprojected
piecewise convection field. -/
theorem motion_of_flow [CompleteSpace W] [FiniteDimensional ℝ V] {w : ℝ → V}
    (f : Flow J B (project ι x) w)
    (load : ∀ s, project ι (G s)=B (w s) (w s)) (T : ℝ) :
    Motion (discrete J ι) (ambient ι) x T (ι ∘ w) G := by
  refine ⟨(ι.continuous.comp f.cont).continuousOn,?_,?_,?_⟩
  · rw [Function.comp_apply,f.initial]; rfl
  · intro s _
    change ι (project ι (ι (w s)))=ι (w s)
    rw [project_embed]
  · intro s _
    let y := -stokesOperator J (w s)-B (w s) (w s)
    refine ⟨ι y,?_,?_⟩
    · simpa only [Function.comp_def,ContinuousLinearMap.zero_apply,zero_add] using
        (hasDerivAt_const s ι.toContinuousLinearMap).clm_apply (f.ode s)
    · change ι (solve J ι (ι y+G s))= -ι (w s)
      rw [← map_neg]
      apply congrArg ι
      apply solve_unique
      rw [map_neg,map_add,project_embed,load]
      unfold y
      abel

/-- Backward pairing on an observation interval. -/
noncomputable def pairing (u : ℝ → W) (a : Heat K P) (t : ℝ) (y : W) (s : ℝ) :=
  ⟪u s,a.E (t-s) y⟫

variable (p : Inverse K P) (a₁ : Heat K P) (m : Motion K P x T u F)
include m

/-- Strong continuity supplies both projected endpoint limits. -/
theorem Motion.pair_cont (ht : t ≤ T) (y : W) :
    ContinuousOn (pairing u a₁ t y) (Icc 0 t) :=
  (m.cont.mono (Icc_subset_Icc_right ht)).inner (𝕜 := ℝ) (a₁.backward_cont y t)

include p

/-- The initial weak pairing is against the common ambient datum. -/
theorem Motion.pair_zero (ht : 0 < t) (y : W) :
    pairing u a₁ t y 0=⟪x,a₁.E t y⟫ := by
  rw [pairing,sub_zero,m.initial,p.orthogonal,a₁.projected p _ ht]

/-- At the observation time only the velocity is projected. -/
theorem Motion.pair_top (ht : t ∈ Ioc 0 T) (y : W) :
    pairing u a₁ t y t=⟪u t,y⟫ := by
  rw [pairing,sub_self,a₁.zero,← p.orthogonal,m.range t ht]

/-- The two stiffness terms cancel inside the time interval. -/
theorem Motion.pair_derivative (ht : t ≤ T) (hs : s ∈ Ioo 0 t) (y : W) :
    HasDerivAt (pairing u a₁ t y) (-⟪F s,a₁.E (t-s) y⟫) s := by
  obtain ⟨v,hv,he⟩ := m.equation s ⟨hs.1,hs.2.trans_le ht⟩
  have hr := sub_pos.mpr hs.2
  have h := hv.inner ℝ (backward_derivative (a₁.d₁ y (t-s) hr))
  have hh := p.cancel he (a₁.ode y (t-s) hr)
  rw [inner_neg_right,hh,inner_add_left,neg_add_rev,add_assoc,neg_add_cancel,add_zero] at h
  exact h

/-- Subtract the two equations after cancellation. The two terms left
are the discrete load against the operator difference and the load
difference against the continuous evolution. -/
theorem compare_derivative (q : Inverse L Q) (a₂ : Heat L Q) (n : Motion L Q x T v G)
    (ht : t ≤ T) (hs : s ∈ Ioo 0 t) (y : W) :
    HasDerivAt (fun r => pairing u a₁ t y r-pairing v a₂ t y r)
      (-⟪G s,(a₁.E (t-s)-a₂.E (t-s)) y⟫-⟪F s-G s,a₁.E (t-s) y⟫) s := by
  have h := (m.pair_derivative p a₁ ht hs y).sub (n.pair_derivative q a₂ ht hs y)
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,inner_sub_left]
  convert h using 1
  ring

end CNSAV.Spatial
