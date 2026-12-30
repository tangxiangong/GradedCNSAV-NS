import CNSAV.MixedEvolution

/-! Pressure recovery for mass, Oseen, and shifted Stokes solves with a common discrete constraint. -/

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
variable {F : Forms X P M Q} {E : Pair F J ι}
    {p q : Q} {x y v w : V} {f g : W} {θ k c : ℝ}

/-- Tested linear equation on the full velocity space. Here x is
the mass term, v the argument of the stiffness, f the unprojected
load moved to the left, and p the pressure multiplier. -/
def Pair.Balance (E : Pair F J ι) (k : ℝ) (x v : V) (f : W) (p : Q) :=
  p ∈ E.pres ∧ ∀ z ∈ E.vel,
    ⟪ι x,z⟫+k*⟪F.grad (ι v),F.grad z⟫+⟪f,z⟫=⟪p,F.div z⟫

/-- Two multipliers for the same equation agree by the original
inf-sup inequality on the mean-zero pressure space. -/
theorem Pair.Balance.unique (b : Stable E A) (a : E.Balance k x v f p)
    (d : E.Balance k x v f q) : p=q := by
  obtain ⟨z,hz,_,h⟩ := b _ (E.pres.sub_mem a.1 d.1)
  rw [inner_sub_left,← a.2 _ hz,← d.2 _ hz,sub_self,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Affine combinations of full solutions, retaining pressure.
The two equations may have different shifts provided the weights
on the stiffness terms agree after scaling. -/
theorem Pair.Balance.combine (a : E.Balance k x v f p) (b : E.Balance c y w g q)
    {r s : ℝ} (h : k*s=r*c) :
    E.Balance k (x+r • y) (v+s • w) (f+r • g) (p+r • q) := by
  refine ⟨E.pres.add_mem a.1 (E.pres.smul_mem _ b.1),?_⟩
  intro z hz
  rw [map_add,map_smul,inner_add_left,real_inner_smul_left,map_add,map_smul,map_add,map_smul,
    inner_add_left,real_inner_smul_left,inner_add_left,real_inner_smul_left,inner_add_left,
    real_inner_smul_left,← a.2 z hz,← b.2 z hz]
  linear_combination ⟪F.grad (ι w),F.grad z⟫*h

variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]

/-- Testing with vectors from the discrete kernel eliminates p. -/
theorem Pair.Balance.projected (a : E.Balance k x v f p) :
    x+k • stokesOperator J v+project ι f=0 := by
  apply ext_inner_right ℝ
  intro z
  have h := a.2 (ι z) (E.member z)
  rw [E.constraint z a.1,ι.inner_map_map,E.test,← test_stokesOperator] at h
  rw [inner_add_left,inner_add_left,real_inner_smul_left,project_test,inner_zero_left,h]

variable [CompleteSpace Q]

/-- A pressure is recovered on the original velocity space from
the projected equation. No inverse inequality or mesh ratio enters. -/
theorem Pair.balance (E : Pair F J ι)
    (h : x+k • stokesOperator J v+project ι f=0) : ∃ p, E.Balance k x v f p := by
  let L := (innerₗ W) (ι x)+k • ((innerₗ M) (F.grad (ι v))).comp F.grad+(innerₗ W) f
  have hz (z : V) : L (ι z)=0 := by
    change ⟪ι x,ι z⟫+k*⟪F.grad (ι v),F.grad (ι z)⟫+⟪f,ι z⟫=0
    rw [ι.inner_map_map,E.test,← test_stokesOperator,← project_test,← real_inner_smul_left,
      ← inner_add_left,← inner_add_left,h,inner_zero_left]
  exact E.pressure L hz

/-- Exact equivalence of the kernel equation and the full mixed
problem with a unique pressure, also at zero shift. -/
theorem Pair.balance_iff (b : Stable E A) :
    (∃! p, E.Balance k x v f p) ↔ x+k • stokesOperator J v+project ι f=0 := by
  refine ⟨fun h => h.choose_spec.1.projected,?_⟩
  intro h
  obtain ⟨p,hp⟩ := E.balance h
  exact ⟨p,hp,fun _ hq => Pair.Balance.unique b hq hp⟩

end CNSAV.FEM
