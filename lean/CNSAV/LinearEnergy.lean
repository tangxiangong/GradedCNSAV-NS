import CNSAV.Normalized
import CNSAV.Grading

/-! The clipped high test for arbitrary sequences in the mixed velocity kernel. -/

namespace CNSAV.Paper
open Scale Weights Set
open scoped RealInnerProductSpace

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] {N n cut : ℕ} {t : ℕ → ℝ} {τ α G T b r : ℝ}

/-- Residual of an arbitrary sequence U in the positive Stokes convention
on the interval from n to n+1. The stage uses the actual cutoff. -/
noncomputable def linearLoad (J : H ≃L[ℝ] V) (cut : ℕ) (t : ℕ → ℝ)
    (U : ℕ → V) (n : ℕ) : V :=
  (t (n+1)-t n)⁻¹ • (U (n+1)-U n)+stokesOperator J (stageValue cut t U (n+1))

/-- The order p = 1+r balance and estimate for a regular interval of U.
Both positive coefficients are functions only of r and the normalized
mesh constant G. The norms at all three orders use the same K integral. -/
def LinearEnergy (J : H ≃L[ℝ] V) (cut : ℕ) (t : ℕ → ℝ)
    (U : ℕ → V) (n : ℕ) (r G : ℝ) : Prop :=
  let p := 1+r
  let q := 1/(Grading.ratio G)^2
  let c := q^2/4
  let C := stageCoeff p (scaleCost r) q
  let L := fractional J 1 r
  let k := t (n+1)-t n
  let s := clipped cut t n
  let d := clipped cut t (n+1)
  let a := s*d*mean p s d
  let W := stageValue cut t U (n+1)
  let F := linearLoad J cut t U n
  let M := highEnergy L p cut t U
  let D := ‖fractional J 2 r W‖^2
  0 < c ∧ 1 ≤ C ∧
  M (n+1)-M n+gap p s d*(d^2*‖L (U (n+1))‖^2+s^2*‖L (U n)‖^2)+2*k*a*D =
    (d^2-s^2)*mean p s d*‖L W‖^2+2*k*a*⟪L F,L W⟫ ∧
  M (n+1)-M n+c*((d-s)/d)*(M (n+1)+M n)+c*k*d^p*D ≤
    C*k*(‖J.symm W‖^2+d^p*‖fractional J 0 r F‖^2)

/-- On a graded grid, every vector sequence satisfies the weighted
order-(1+r) test on both sides of any cutoff retaining the two starts.
No time-step restriction, evolution equation or initial bound is needed. -/
theorem Grading.linear_energy (g : Grading N t τ α G) (J : H ≃L[ℝ] V)
    (U : ℕ → V) (hr : r ∈ Ioo (0:ℝ) (1/2)) (hc : 2 ≤ cut)
    (lo : 2 ≤ n) (hi : n < N+2) : LinearEnergy J cut t U n r G := by
  unfold LinearEnergy
  intro p q c C L k s d a W F M D
  have sp := scale J hr le_rfl
  have hq : 0 < q := one_div_pos.mpr (zero_lt_one.trans_le g.grid.nodeRatio_pos)
  have hq' : q ≤ 1 := (div_le_one (zero_lt_one.trans_le g.grid.nodeRatio_pos)).mpr
    g.grid.nodeRatio_pos
  have hC : 1 ≤ C := by
    apply le_add_of_nonneg_right
    have := zero_lt_one.trans_le sp.one
    unfold youngCoeff
    positivity
  have hcq : c ≤ q/2 := by unfold c; nlinarith
  have hs : 0 < s := g.time_pos (by omega : 1 ≤ min n cut) (by omega)
  have hsd : s ≤ d := nodes_mono g.inc (min_le_min (Nat.le_succ n) le_rfl)
    ((min_le_left _ _).trans hi)
  have hd := hs.trans_le hsd
  have hk : 0 < k := sub_pos.mpr (g.inc n hi)
  have eq : U (n+1)-U n+k • stokesOperator J W=k • F := by
    change _=k • (k⁻¹ • (U (n+1)-U n)+stokesOperator J W)
    rw [smul_add,smul_inv_smul₀ hk.ne']
  have dissip : ⟪L (stokesOperator J W),L W⟫ = D := by
    unfold L D
    rw [sp.stiffness,fractional_image,zero_add]
  refine ⟨by unfold c; positivity,hC,?_,?_⟩
  · rw [← dissip]
    exact DirectEnergy.clipped_balance (stokesOperator J).toLinearMap L
      (U (n+1)) (U n) W F hs hsd p
      (clipped_stage t U lo (g.time_pos (by omega) hi.le) (g.inc n hi)) eq
  · have hD : 0 ≤ D := sq_nonneg _
    have h := forced_high_step (J := J) (U := U) g.zero g.inc hc F L lo hi
      sp.lower.le sp.upper.le hq (clipped_ratio g.grid g.zero g.inc hc lo hi) eq
      (dissip.symm ▸ hD) (sp.high_test W hd hq) (sp.test F W)
    change M (n+1)-M n+c*(d-s)/d*(M (n+1)+M n)+
      q/2*k*d^p*⟪L (stokesOperator J W),L W⟫ ≤
      C*(k*‖J.symm W‖^2)+k*d^p*‖fractional J 0 r F‖^2 at h
    rw [dissip, mul_div_assoc] at h
    have loss := mul_le_mul_of_nonneg_right hcq (show 0 ≤ k*d^p*D by positivity)
    have rhs := mul_le_mul_of_nonneg_right hC
      (show 0 ≤ k*d^p*‖fractional J 0 r F‖^2 by positivity)
    linarith only [loss,h,rhs]

/-- The original partition and physical switch yield the same inequality
at every regular index. The grade normalization precedes the choice of
space, trajectory and number of time steps. -/
theorem Partition.linear_energy (g : Partition N t τ α G T) (hb : b < T)
    (J : H ≃L[ℝ] V) (U : ℕ → V) (hr : r ∈ Ioo (0:ℝ) (1/2))
    (lo : 2 ≤ n) (hi : n < N+2) :
    LinearEnergy J (cutoff N t b) t U n r (normalize G T α) :=
  g.grading.linear_energy J U hr (g.cutoff_bounds hb).1 lo hi

end CNSAV.Paper
