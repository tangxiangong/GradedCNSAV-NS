import CNSAV.Stationary

/-! Duality and both endpoint approximation estimates for the mixed
Ritz projection. The operator error uses an arbitrary ambient L² load. -/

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
variable {Y : Pressures Q} (a : Elliptic F Y K A) (m : MeshEstimates E Y h A)

/-- Mesh-independent constant for the two orders of Ritz approximation. -/
noncomputable def ritzCost (A : ℝ) := (2*A^2+1)*mixedFactor A*A

/-- Positivity of the Ritz approximation constant. -/
theorem ritzCost_pos (ha : 0 < A) : 0 < ritzCost A := by
  have := mixedFactor_pos ha.le
  unfold ritzCost
  positivity

include a m

/-- Duality improves the mass error by one power of h relative to the
coupled velocity and pressure error. -/
theorem Mixed.mass (r : Mixed E z π w q) :
    ‖z-ι w‖ ≤ 2*A^2*h*(‖F.grad (z-ι w)‖+‖π-q‖) := by
  obtain ⟨ζ,hζ,he,hreg⟩ := a.regular (z-ι w)
  have hf := a.domain (z-ι w)
  obtain ⟨v,hv,hh⟩ := m.velocity _ hf
  obtain ⟨q₀,hq,hp⟩ := m.pressure ζ hζ
  have ha := a.one
  have ht := m.pos
  have hm := add_le_add hh hp
  rw [← mul_add] at hm
  have hm' := hm.trans (mul_le_mul_of_nonneg_left hreg (by positivity : 0 ≤ A*h))
  have h₁ := (r.duality_bound (X.regular hf) (a.inverse.range _) he hv hq).trans
    (mul_le_mul_of_nonneg_left hm' (by positivity))
  rcases (norm_nonneg (z-ι w)).eq_or_lt with h|h
  · rw [← h]
    positivity
  apply le_of_mul_le_mul_right _ h
  linarith only [h₁]

/-- Combined estimate, prior to selecting the approximants. -/
theorem Mixed.combined (r : Mixed E z π w q) {v : W} (hv : v ∈ E.vel)
    {q₀ : Q} (hq : q₀ ∈ E.pres) :
    ‖z-ι w‖+h*‖F.grad (z-ι w)‖ ≤
      (2*A^2+1)*mixedFactor A*h*(‖F.grad (z-v)‖+‖π-q₀‖) := by
  have ha := zero_le_one.trans a.one
  have ht := m.pos
  have he := r.quasi_optimal m.stable ha hq hv
  have h := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2*A^2+1)*h)
  linarith only [h,r.mass a m,mul_nonneg ht.le (norm_nonneg (π-q))]

variable [CompleteSpace Q]

/-- First-order accuracy in mass and H¹ stability at the Dirichlet
endpoint, with an arbitrary mean-zero mass pressure. -/
theorem Ritz.rough (r : Ritz E z π w) :
    ‖z-ι w‖+h*X.grad (z-ι w) ≤ ritzCost A*h*(X.grad z+‖π‖) := by
  obtain ⟨q,hq⟩ := r.mixed
  have h := hq.combined a m (E.vel.zero_mem) (E.pres.zero_mem)
  rw [sub_zero,sub_zero,F.norm _ r.error_dir,F.norm _ r.dir] at h
  have ha := a.one
  have hm := mixedFactor_pos (zero_le_one.trans ha)
  have ht := m.pos
  unfold ritzCost
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) ha) ht.le) (add_nonneg (X.grad_nonneg _) (norm_nonneg _)))

/-- Second-order mass accuracy and first-order gradient accuracy for
a strong velocity and a regular pressure. -/
theorem Ritz.strong (r : Ritz E z π w) (hz : z ∈ X.reg) (hp : π ∈ Y.space) :
    ‖z-ι w‖+h*X.grad (z-ι w) ≤ ritzCost A*h^2*(X.hess z+Y.cost π) := by
  obtain ⟨q,hq⟩ := r.mixed
  obtain ⟨v,hv,hh⟩ := m.velocity _ hz
  obtain ⟨q₀,hq₀,he⟩ := m.pressure _ hp
  have hc := hq.combined a m hv hq₀
  rw [F.norm _ r.error_dir] at hc
  have ht := m.pos
  have hm := mixedFactor_pos (zero_le_one.trans a.one)
  apply (hc.trans (mul_le_mul_of_nonneg_left (add_le_add hh he) (by positivity))).trans_eq
  unfold ritzCost
  ring

variable [CompleteSpace W] [CompleteSpace H] [CompleteSpace V]
    [FiniteDimensional ℝ V]

/-- Stationary velocity error with an arbitrary mass force. In particular
the discrete force need not lie in the continuous solenoidal subspace. -/
theorem stationary (x : W) :
    ‖K x-ι (solve J ι x)‖+h*X.grad (K x-ι (solve J ι x)) ≤
      ritzCost A*A*h^2*‖x‖ := by
  obtain ⟨π,hπ,he,hr⟩ := a.regular x
  have r := E.ritz_load (X.regular (a.domain x)) (a.inverse.range x) he
  have h := ritzCost_pos (zero_lt_one.trans_le a.one)
  exact ((r.strong a m (a.domain x) hπ).trans
    (mul_le_mul_of_nonneg_left hr (by positivity))).trans_eq (by ring)

/-- The stationary comparison in operator norm for use in the two
backward heat evolutions. -/
theorem stationary_norm (hc : ritzCost A*A ≤ C) :
    ‖K-discrete J ι‖ ≤ C*h^2 := by
  have ha := zero_lt_one.trans_le a.one
  have ht := m.pos
  have hC := (mul_pos (ritzCost_pos ha) ha).trans_le hc
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (le_add_of_nonneg_right
    (mul_nonneg ht.le (X.grad_nonneg (K x-ι (solve J ι x))))).trans
  exact (stationary a m x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (norm_nonneg _))

end CNSAV.FEM
