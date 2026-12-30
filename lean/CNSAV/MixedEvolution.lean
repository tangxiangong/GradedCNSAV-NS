import CNSAV.Advection
import CNSAV.Reference

/-! The mixed velocity-pressure evolution and its projection onto the kernel. -/

namespace CNSAV.FEM
open Spatial
open scoped RealInnerProductSpace

variable {W M Q H V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Fields W} {K P : W →L[ℝ] W} {J : H ≃L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
    {C A h : ℝ}
open Set MeasureTheory Filter Scale Paper LocalLoad
variable {Ω : Polygon} {n k : ℕ} {mesh : Triangulation Ω n h A}
    {F : Forms X P M Q} {E : Pair F J ι} {Y : Pressures Q} {D : W →L[ℝ] W}
variable {e : Element} {L : Coordinates W Q} {u v w : W}
variable {S : Sobolev W} {r : ℝ} {B : W → ℝ}
variable {O : ScalarOps W Q} {G : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    {x : W} {f : ℝ → W} {y : ℝ → V} {q p : ℝ → Q}

/-- Galerkin equation in the original velocity and pressure spaces.
The derivative and all tests are taken in the ambient mass spaces. -/
structure MixedEvolution (E : Pair F J ι) (D : W →L[ℝ] W)
    (x : W) (f : ℝ → W) (p : ℝ → Q) : Prop where
  /-- Initial mass projection. -/
  initial : f 0=ι (project ι x)
  /-- Velocity and pressure are conforming elements. -/
  member : ∀ s, f s ∈ E.vel ∧ p s ∈ E.pres
  /-- Discrete divergence equation at each time. -/
  constraint : ∀ s, ∀ q ∈ E.pres, ⟪q,F.div (f s)⟫=0
  /-- Evolution with the original advecting projector and pressure. -/
  momentum : ∀ s, ∃ z, HasDerivAt f z s ∧ ∀ v ∈ E.vel,
    ⟪z,v⟫+⟪X.adv (D (f s)) (f s),v⟫+⟪F.grad (f s),F.grad v⟫=⟪p s,F.div v⟫

omit [CompleteSpace H] in
/-- Skew-adjointness of the two advected slots after projection. -/
theorem Galerkin.antisymmetric (g : Galerkin X P D ι J G Z)
    (a : Advection X P) (u v w : V) : ⟪G u v,w⟫= -⟪G u w,v⟫ := by
  rw [← g.load,← g.load,project_test,project_test]
  exact a.skew _ (g.flux.bounded _) (g.flux.solenoidal _) _ (g.dir _) _ (g.dir _)

omit [CompleteSpace H] in
/-- The mixed constraint identifies the ambient field with its
embedding from the kernel coordinates. -/
theorem MixedEvolution.embed (m : MixedEvolution E D x f p) (s : ℝ) :
    ι (project ι (f s))=f s := by
  obtain ⟨v,hv⟩ := (E.range _).mpr ⟨(m.member s).1,m.constraint s⟩
  rw [← hv,project_embed]

/-- Restrict the original evolution to discrete solenoidal tests.
The right side is the same bilinear field as in the time scheme. -/
theorem MixedEvolution.projected (m : MixedEvolution E D x f p) (g : Galerkin X P D ι J G Z)
    (a : Advection X P) : Flow J G (project ι x) (fun s => project ι (f s)) := by
  refine ⟨by rw [m.initial,project_embed],fun v w => ?_,fun s => ?_⟩
  · linarith only [g.antisymmetric a v w w]
  obtain ⟨z,hz,he⟩ := m.momentum s
  have hy : project ι z= -stokesOperator J (project ι (f s))-G (project ι (f s))
      (project ι (f s)) := by
    apply ext_inner_right ℝ
    intro v
    have h := he (ι v) (E.member v)
    rw [E.constraint _ (m.member s).2] at h
    rw [inner_sub_left,inner_neg_left,test_stokesOperator,← E.test,← g.load,project_test,
      project_test,m.embed]
    linarith only [h]
  rw [← hy]
  simpa only [ContinuousLinearMap.zero_apply,zero_add] using (hasDerivAt_const s (project ι)).clm_apply hz

omit [CompleteSpace H] in
/-- For a fixed velocity the pressure on each time slice is
uniquely determined by the ordinary inf-sup condition. -/
theorem MixedEvolution.pressure_unique (m : MixedEvolution E D x f p)
    (b : MixedEvolution E D x f q) (stable : Stable E A) : p=q := by
  funext s
  obtain ⟨z,hz,hm⟩ := m.momentum s
  obtain ⟨w,hw,hb⟩ := b.momentum s
  rw [hz.unique hw] at hm
  obtain ⟨v,hv,_,h⟩ := stable _ (E.pres.sub_mem (m.member s).2 (b.member s).2)
  rw [inner_sub_left,← hm _ hv,← hb _ hv,sub_self,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

variable [CompleteSpace Q]

/-- Recover a pressure on the whole velocity space for every
time slice of the Galerkin solution. -/
theorem Galerkin.mixed (g : Galerkin X P D ι J G Z) (E : Pair F J ι)
    (flow : Flow J G (project ι x) y) :
    ∃ p, MixedEvolution E D x (fun s => ι (y s)) p := by
  let z s := -stokesOperator J (y s)-G (y s) (y s)
  let L (s : ℝ) := (innerₗ W) (ι (z s))+(innerₗ W) (X.adv (D (ι (y s))) (ι (y s)))+
    ((innerₗ M) (F.grad (ι (y s)))).comp F.grad
  have h (s) (v) : L s (ι v)=0 := by
    change ⟪ι (z s),ι v⟫+⟪X.adv (D (ι (y s))) (ι (y s)),ι v⟫+
      ⟪F.grad (ι (y s)),F.grad (ι v)⟫=0
    rw [ι.inner_map_map,← project_test,g.load,E.test,← test_stokesOperator]
    unfold z
    rw [inner_sub_left,inner_neg_left]
    ring
  choose p hp hm using fun s => E.pressure (L s) (h s)
  refine ⟨p,by rw [flow.initial],fun s => ⟨E.member _,hp s⟩,fun _ _ hq => E.constraint _ hq,
    fun s => ⟨ι (z s),?_,hm s⟩⟩
  simpa only [ContinuousLinearMap.zero_apply,zero_add] using (hasDerivAt_const s ι.toContinuousLinearMap).clm_apply (flow.ode s)

end CNSAV.FEM
