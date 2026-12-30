import CNSAV.RitzBounds

/-! Uniqueness and both coupled pressure estimates for the mixed Stokes projection. -/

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
variable {F : Forms X P M Q} {E : Pair F J ι} {z : W} {π q q' : Q} {w w' : V}
    {Y : Pressures Q}

/-- Kernel uniqueness and inf-sup determine both mixed unknowns. -/
theorem Mixed.unique (hs : Stable E A) (a : Mixed E z π w q) (b : Mixed E z π w' q') :
    w=w' ∧ q=q' := by
  have he := a.toRitz.unique b.toRitz
  subst w'
  obtain ⟨v,hv,_,h⟩ := hs _ (E.pres.sub_mem a.pres b.pres)
  have hh := (a.orthogonal _ hv).symm.trans (b.orthogonal _ hv)
  rw [inner_sub_left,inner_sub_left] at hh
  have hz : ⟪q,F.div v⟫-⟪q',F.div v⟫=0 := by linarith only [hh]
  rw [inner_sub_left,hz,mul_zero] at h
  exact ⟨rfl,sub_eq_zero.mp (norm_le_zero_iff.mp h)⟩

/-- At the first endpoint the zero approximants charge only
gradient mass of the velocity and mass of the pressure. -/
theorem Mixed.first (s : Stable E A) (ha : 0 ≤ A) (a : Mixed E z π w q) :
    ‖F.grad (z-ι w)‖+‖π-q‖ ≤ mixedFactor A*(‖F.grad z‖+‖π‖) := by
  simpa only [sub_zero] using a.quasi_optimal s ha E.pres.zero_mem E.vel.zero_mem

/-- For H² velocities and H¹ pressures use simultaneous first-order
trials. The pressure error keeps its unweighted physical mass norm. -/
theorem Mixed.second (m : MeshEstimates E Y h A) (ha : 0 ≤ A)
    (a : Mixed E z π w q) (hz : z ∈ X.reg) (hp : π ∈ Y.space) :
    ‖F.grad (z-ι w)‖+‖π-q‖ ≤ mixedFactor A*(A*h)*(X.hess z+Y.cost π) := by
  obtain ⟨y,hy,he⟩ := m.velocity _ hz
  obtain ⟨p,hp,he'⟩ := m.pressure _ hp
  apply (a.quasi_optimal m.stable ha hp hy).trans
  rw [mul_assoc, mul_add (A*h)]
  exact mul_le_mul_of_nonneg_left (add_le_add he he') (mixedFactor_pos ha).le

end CNSAV.FEM
