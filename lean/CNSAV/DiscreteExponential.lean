import CNSAV.Semigroup
import CNSAV.MassProjection
import CNSAV.ExponentialPath

/-! Identification of the projected homogeneous evolution with the finite element exponential. -/

namespace CNSAV.Spatial
open Set Filter
open scoped RealInnerProductSpace Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {K L P Q : W →L[ℝ] W} {t s T C h : ℝ}
open Paper

variable [CompleteSpace W] {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
variable [FiniteDimensional ℝ V]

/-- The projected matrix exponential, embedded isometrically in the
ambient velocity space. The sign corresponds to positive stiffness. -/
noncomputable def matrixHeat (J : H ≃L[ℝ] V) (ι : V →ₗᵢ[ℝ] W) (t : ℝ) :=
  ι.toContinuousLinearMap.comp
    ((NormedSpace.exp ℝ (t • (-stokesOperator J))).comp (project ι))

/-- The projected series is the unique discrete evolution at all
nonnegative times, even on a force outside the solenoidal space. -/
theorem Heat.matrix (u : Heat (discrete J ι) (ambient ι)) (ht : 0 ≤ t) :
    u.E t=matrixHeat J ι t := by
  ext x
  symm
  let v := project ι x
  let G := -stokesOperator J
  let w := fun (j : ℕ) s => ι (exponentialJet G j s v)
  have hd (s) : HasDerivAt (w 0) (w 1 s) s := by
    simpa only [ContinuousLinearMap.zero_apply,zero_add] using
      (hasDerivAt_const s ι.toContinuousLinearMap).clm_apply (exponentialJet_strong G 0 v s)
  have h₀ : w 0 0=ambient ι x := by unfold w; rw [exponentialJet_zero]; rfl
  have he (s) : discrete J ι (w 1 s)= -w 0 s := by
    change ι (solve J ι (ι (exponentialJet G 1 s v)))= -ι (exponentialJet G 0 s v)
    rw [← map_neg]
    congr 1
    apply solve_unique
    rw [project_embed,map_neg,exponentialJet,exponentialJet,pow_one,pow_zero,one_mul]
    rfl
  have h := u.compare (discrete_inverse J ι) (g := w 1) ht h₀
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s) (fun s _ => he s)
  simpa only [w,exponentialJet,pow_zero,one_mul] using h

end CNSAV.Spatial
