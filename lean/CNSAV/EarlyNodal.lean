import CNSAV.Jump

/-! The early nodal gradient sum and both restart energies are
bounded by one constant independent of the two meshes. -/

namespace CNSAV.Paper
open scoped RealInnerProductSpace BigOperators
open DiscreteInitial

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {N n i j cut : ℕ} {t : ℕ → ℝ} {τ α K R C p γ a b ρ δ ε : ℝ}
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {Z : Seminorm ℝ V}
    {L D : V →ₗ[ℝ] V} {u₀ z : V} {u : ℝ → V} {U P : ℕ → V} {S : ℕ → ℝ}

/-- Common mass, high norm and nodal gradient budget through the restart. -/
noncomputable def earlyCap (g : Grid N t τ α) (K R p δ : ℝ) :=
  δ+stageCoeff p K (1/g.nodeRatio)*(R+1)+(1+4*K^2)*(R+1)+jumpCost g K p*δ

variable {g : Grid N t τ α} (sol : WeightedTrajectory (N+2) cut t 1 γ u₀ J B U P S)
    (init : ‖u₀‖^2 ≤ R) (hγ : 0 ≤ γ) (sp : Fractional J B Z L D p K)
    (e : Early g L Z U j cut p δ ε)
include sol init hγ sp e

/-- The initial high energies also bound the weighted strong norm of
each computed velocity. -/
theorem Early.strong (lo : 1 ≤ i) (hi : i ≤ j) :
    Real.sqrt (t i)*Z (U i) ≤ Real.sqrt (strongCost K R p*δ^(1/p)) := by
  have ht := hi.trans (e.before.trans sol.last)
  have hm := e.high i lo hi
  rw [highEnergy,clipped,min_eq_left (hi.trans e.before)] at hm
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (sol.time_nonneg ht)]
  exact sp.strong_weight (sol.time_nonneg ht) (joint_mass sol init hγ ht).1 hm

/-- Control of both the pointwise weighted gradient and the full nodal
Dirichlet sum, including the two backward Euler endpoints. -/
theorem Early.nodal (lo : 1 ≤ i) (hi : i ≤ j) :
    let E := regularityEnergy L p (stageCoeff p K (1/g.nodeRatio)) cut t S U i
    E+(∑ n ∈ Finset.range i, k t (n+1)*‖J.symm (U (n+1))‖^2) ≤ earlyCap g K R p δ ∧
    t i*‖J.symm (U i)‖^2 ≤ K^2*E := by
  intro E
  let M := highEnergy L p cut t U
  let F := fun n => if n < 2 then 0 else nodalCost g M n
  let A := stageCoeff p K (1/g.nodeRatio)
  have hj := hi.trans e.before
  have hN := hj.trans sol.last
  have hr := zero_lt_one.trans_le g.nodeRatio_pos
  obtain ⟨_,_,hg,hA,_⟩ := g.local_constants sp.one ((sq_nonneg _).trans init) (p := p)
  have hx := e.high i lo hi
  have hd := (high_nonneg L U cut p (sol.time_nonneg (by omega : min i cut ≤ N+2))).trans hx
  have hF : ∑ n ∈ Finset.range i, F n ≤ δ := by
    rcases eq_or_lt_of_le lo with rfl|h
    · simpa [F] using hd
    obtain ⟨l,hl⟩ : ∃ l, i=2+l := ⟨i-2,by omega⟩
    rw [hl,Finset.sum_range_add]
    have hzero : ∑ n ∈ Finset.range 2, F n=0 :=
      Finset.sum_eq_zero (fun n hn => if_pos (Finset.mem_range.mp hn))
    rw [hzero,zero_add]
    apply le_trans _ (e.series l (by omega))
    exact Finset.sum_le_sum (fun n _ => by
      unfold F; rw [if_neg (by omega : ¬2+n < 2),Nat.add_comm 2 n])
  have hu := sol.stable zero_le_one hγ hN
  have h₁ : E ≤ δ+A*(R+1) := add_le_add hx (mul_le_mul_of_nonneg_left
    (hu.trans (add_le_add init le_rfl)) (zero_le_one.trans hA))
  have h₂ : ∑ n ∈ Finset.range i, spentEnergy J 1 γ cut t U S n ≤ R+1 := by
    linarith only [sol.energy_sum hN,init,sq_nonneg ‖U i‖,sq_nonneg (S i)]
  have hJ : 0 ≤ jumpCost g K p := by unfold jumpCost; positivity
  constructor
  · have hb := Finset.sum_le_sum (s := Finset.range i) (fun n hn =>
      nodal_test sol hγ g sp ((Finset.mem_range.mp hn).trans_le hj))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hb
    have h₃ := hb.trans (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (mul_le_mul_of_nonneg_left hF hJ))
    apply (add_le_add h₁ h₃).trans_eq
    unfold earlyCap A
    ring
  · have h₃ := sp.first (sol.time_nonneg hN) (U i)
    apply h₃.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold E regularityEnergy highEnergy clipped
    rw [min_eq_left hj,add_comm]
    exact add_le_add le_rfl ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) hA))

end CNSAV.Paper
