import CNSAV.Forms

/-! The mixed Stokes projection with an arbitrary pressure. Its velocity
is found on the discrete kernel. The pressure is recovered on the whole
velocity space by factoring the residual through the divergence. -/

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
variable {z : W} {π q : Q} {w : V}

/-- The projected equation, tested only on discrete solenoidal fields. -/
structure Ritz (E : Pair F J ι) (z : W) (π : Q) (w : V) : Prop where
  /-- No-slip input. -/
  dir : z ∈ X.dir
  /-- Continuous solenoidal input. -/
  sol : P z=z
  /-- Velocity equation on the kernel. -/
  test : ∀ v, ⟪F.grad (z-ι w),F.grad (ι v)⟫=⟪π,F.div (ι v)⟫

/-- Galerkin orthogonality for the coupled velocity and pressure. -/
structure Mixed (E : Pair F J ι) (z : W) (π : Q) (w : V) (q : Q) : Prop extends
    Ritz E z π w where
  /-- Pressure normalization and finite element membership. -/
  pres : q ∈ E.pres
  /-- Orthogonality for all velocity tests. -/
  orthogonal : ∀ v ∈ E.vel, ⟪F.grad (z-ι w),F.grad v⟫=⟪π-q,F.div v⟫

/-- The velocity error is a Dirichlet field. -/
theorem Ritz.error_dir (r : Ritz E z π w) : z-ι w ∈ X.dir :=
  X.dir.sub_mem r.dir (E.conforming _)

/-- Orthogonality against discrete pressures. -/
theorem Ritz.divergence (r : Ritz E z π w) (hq : q ∈ E.pres) : ⟪q,F.div (z-ι w)⟫=0 := by
  rw [map_sub,F.zero z r.dir r.sol,inner_sub_right,E.constraint _ hq,inner_zero_right,sub_zero]

/-- Uniqueness of the mixed Ritz velocity, regardless of the pressure. -/
theorem Ritz.unique {w' : V} (r : Ritz E z π w) (r' : Ritz E z π w') : w=w' := by
  have hh := (r.test (w-w')).trans (r'.test (w-w')).symm
  rw [← sub_eq_zero,← inner_sub_left,← map_sub,sub_sub_sub_cancel_left,← map_sub,
    ← neg_sub w w',map_neg,map_neg,inner_neg_left,neg_eq_zero,E.test,
    real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at hh
  exact sub_eq_zero.mp (J.symm.injective (hh.trans (map_zero _).symm))

/-- Recovery of the mixed pressure for any solution on the kernel. -/
theorem Ritz.mixed [CompleteSpace Q] (r : Ritz E z π w) : ∃ q, Mixed E z π w q := by
  let L := ((innerₗ Q) π).comp F.div-((innerₗ M) (F.grad (z-ι w))).comp F.grad
  have he (v) : L v=⟪π,F.div v⟫-⟪F.grad (z-ι w),F.grad v⟫ := rfl
  obtain ⟨q,hq,h⟩ := E.pressure L (fun v => by rw [he,r.test,sub_self])
  refine ⟨q,r,hq,fun v hv => ?_⟩
  have hl := h v hv
  rw [he] at hl
  rw [inner_sub_left]
  linarith only [hl]

variable [CompleteSpace H] [CompleteSpace V] [FiniteDimensional ℝ V]

/-- Construct the velocity of the mixed Ritz pair by inverting the
positive discrete stiffness on the Riesz representative of its load. -/
theorem Pair.ritz (E : Pair F J ι) (hz : z ∈ X.dir) (hs : P z=z) (π : Q) :
    ∃ w, Ritz E z π w := by
  let L := (((innerₗ M) (F.grad z)).comp F.grad-((innerₗ Q) π).comp F.div).comp ι.toLinearMap
  let f := (InnerProductSpace.toDual ℝ V).symm L.toContinuousLinearMap
  let w := (Paper.stokes J).symm f
  refine ⟨w,hz,hs,fun v => ?_⟩
  have he : stokesOperator J w=f := (Paper.stokes J).apply_symm_apply _
  have hf : ⟪f,v⟫=⟪F.grad z,F.grad (ι v)⟫-⟪π,F.div (ι v)⟫ :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := v) (y := L.toContinuousLinearMap)
  rw [map_sub,inner_sub_left,E.test,← test_stokesOperator,he,hf,sub_sub_cancel]

variable [CompleteSpace W]

/-- For a stationary load f, the Ritz velocity is the discrete
Stokes inverse applied to the same unprojected force. -/
theorem Pair.ritz_load (E : Pair F J ι) (hz : z ∈ X.dir) (hs : P z=z)
    {f : W} (eq : ∀ v ∈ X.dir, ⟪F.grad z,F.grad v⟫=⟪f,v⟫+⟪π,F.div v⟫) :
    Ritz E z π (solve J ι f) := by
  refine ⟨hz,hs,fun v => ?_⟩
  rw [map_sub,inner_sub_left,E.test,← test_stokesOperator,solve_eq,project_test,eq _ (E.conforming _)]
  ring

/-- Force representation of the mixed projection on a regular input. -/
theorem Ritz.image (r : Ritz E z π w) {f : W}
    (eq : ∀ v ∈ X.dir, ⟪F.grad z,F.grad v⟫=⟪f,v⟫+⟪π,F.div v⟫) :
    stokesOperator J w=project ι f := by
  rw [r.unique (E.ritz_load r.dir r.sol eq),solve_eq]

end CNSAV.FEM
