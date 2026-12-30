import CNSAV.StripAbsorption

/-! A fractional Hardy bound for the sum of weighted strip masses in a convex polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace BoundaryStrip
variable {B : Radii Ω} {r t d s K : ℝ} {N i j : ℕ}
    {x y z : Plane}
variable {g : Plane → ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : Plane → E} {R : ℝ}
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Disjointness bounds every finite collection of interior shell energies
by the original double integral, independently of the number of levels. -/
theorem shell_sum (B : Radii Ω) (hk : 1 < K)
    (hi : Integrable (differences r f) ((area Ω).prod (area Ω))) (n : ℕ) :
    ∑ j ∈ Finset.range n, shell B K (length K j) r f ≤ interiorEnergy Ω r f := by
  let U := fun j => annulus B K (length K j)
  have he := integral_biUnion_finset (Finset.range n) (s := U)
    (fun _ _ => annulus_measurable _ _ _) (fun i _ j _ h => disjoint_annuli B hk h)
    (fun _ _ => hi.integrableOn)
  unfold shell
  rw [← he]
  exact integral_mono_measure Measure.restrict_le_self (Eventually.of_forall (nonneg r f)) hi

private theorem partial_bound {W Y : ℕ → ℝ} {C H : ℝ} (hc : 0 ≤ C)
    (hw : ∀ j, 0 ≤ W j) (h : ∀ j, W (j+1) ≤ W j/2+C*Y j) (n : ℕ)
    (hy : ∑ j ∈ Finset.range n, Y j ≤ H) :
    ∑ j ∈ Finset.range n, W j ≤ 2*(W 0+C*H) := by
  have he := Finset.sum_le_sum (s := Finset.range n) (fun j _ => h j)
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum] at he
  have ht : (∑ j ∈ Finset.range n, W (j+1))+W 0 = (∑ j ∈ Finset.range n, W j)+W n := by
    rw [← Finset.sum_range_succ',Finset.sum_range_succ]
  linarith only [he,ht,hw n,mul_le_mul_of_nonneg_left hy hc]

/-- The singular denominator is summable on the successive strips.
Only the mass and the intrinsic fractional integral occur on the right. -/
theorem Parameters.hardy (a : Parameters B r K N) (hr : 0 < r)
    (hf : Measurable f) (hm : Integrable (fun x => ‖f x‖^2))
    (hi : Integrable (differences r f) ((area Ω).prod (area Ω))) (n : ℕ) :
    (∑ j ∈ Finset.range n, weighted B r (length K j) f) ≤
      2*(massSq f+cost B K r/size B*interiorEnergy Ω r f) := by
  have hK := zero_lt_one.trans a.one
  have ha := B.pos
  have hb := size_pos B
  let W := fun j => weighted B r (length K j) f
  have hw (j) : 0 ≤ W j := div_nonneg (mass_nonneg _ _ _)
    (Real.rpow_nonneg (scale_bounds a.one _).1.le _)
  have h (j) : W (j+1) ≤ W j/2 + cost B K r/size B*shell B K (length K j) r f := by
    have he := a.absorption hr (scale_bounds a.one (j+1)).1
      (by rw [length_next a.one]; exact (scale_bounds a.one _).2) hf hm hi
    rw [length_next a.one] at he
    exact he
  have h₀ : W 0 ≤ massSq f := by
    simpa [W,weighted,length] using mass_bound B 1 hm
  exact (partial_bound (by unfold cost; positivity) hw h n (shell_sum B a.one hi n)).trans
    (by gcongr)

end BoundaryStrip

end CNSAV.Domain
