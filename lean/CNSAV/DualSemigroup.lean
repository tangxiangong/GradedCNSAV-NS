import CNSAV.DualAction
import CNSAV.PolygonEstimates
import CNSAV.LinearEstimates

/-! The two dual bounds on projected Stokes evolutions for arbitrary Lebesgue data. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {A C h ε r t : ℝ} {hs : strong Ω ≤ bounded Ω}
    {K L P : Velocity Ω →L[ℝ] Velocity Ω} {a : Heat K (helm Ω)}
    {b : Heat L P} {g : Plane → Plane} {F : Plane → Tensor}

/-- Testing an evolved distributional row divergence requires the
negative weak gradient of the backward velocity. -/
noncomputable def divergenceTest (E : Velocity Ω →L[ℝ] Velocity Ω) :=
  -((grad Ω).comp E.toLinearMap)

/-- Difference estimate for every datum in L^(2/(1+ε)). The output
is characterized by testing against every L² velocity. -/
theorem dual_difference (p : ContinuousStokes (fields hs) K (helm Ω) C)
    (q : Conforming (fields hs) L P)
    (st : StrongBounds Ω ε A) (e : FieldEstimates (fields hs) (helm Ω) ε C)
    (he : ε ∈ Ioo (0:ℝ) (1/2)) (hh : 0 < h) (stat : ‖K-L‖ ≤ C*h^2)
    (a : Heat K (helm Ω)) (b : Heat L P) (ht : 0 < t)
    (hg : MemLp g (index (1+ε)) (area Ω)) :
    ∃ z, DualAction (a.E t-b.E t).toLinearMap g z ∧
      ‖z‖ ≤ velocityCost ε C*h^(2-2*ε)*t^(ε/2-1)*
        (eLpNorm g (index (1+ε)) (area Ω)).toReal := by
  have hr : 1-ε ∈ Icc (0:ℝ) 2 := ⟨by linarith [he.2],by linarith [he.1]⟩
  rw [show 1+ε=2-(1-ε) by ring] at hg ⊢
  apply dual_action hr hg
  intro x hx
  have hd := linear_difference p q a b e he.1 (by linarith [he.2]) hh stat ht hx
  exact ⟨(st.velocity _ hd.1).1,hd.2.2⟩

/-- Divergence estimate on tensors in L^(1/(1-ε/2)). The test is
the gradient of a no-slip function and no boundary extension of the
load or classical divergence is assumed. -/
theorem dual_divergence (p : ContinuousStokes (fields hs) K (helm Ω) C)
    (st : StrongBounds Ω ε A) (e : FieldEstimates (fields hs) (helm Ω) ε C)
    (he : ε ∈ Ioo (0:ℝ) (1/2)) (a : Heat K (helm Ω)) (ht : 0 < t)
    (hF : MemLp F (index (2-ε)) (area Ω)) :
    ∃ z, DualAction (divergenceTest (a.E t)) F z ∧
      ‖z‖ ≤ gradientCost ε C*t^(ε/2-1)*(eLpNorm F (index (2-ε)) (area Ω)).toReal := by
  apply dual_action ⟨he.1.le,by linarith [he.2]⟩ hF
  intro x hx
  have hd := p.gradient a e he.1 (by linarith [he.2]) ht hx
  change -grad Ω (a.E t x) ∈ _ ∧ normAt ε (-grad Ω (a.E t x)) ≤ _
  refine ⟨(finiteAt Ω Tensor ε).neg_mem (st.gradient _ hd.1).1,?_⟩
  rw [← neg_one_smul ℝ (grad Ω _),normAt_smul,norm_neg,norm_one,one_mul]
  exact hd.2

/-- On square-integrable data the dual definition gives precisely
the difference of the two projected operators. -/
theorem difference_action (p : Inverse K (helm Ω)) (q : Inverse L P)
    (a : Heat K (helm Ω)) (b : Heat L P) (ht : 0 < t) (x : Velocity Ω) :
    DualAction (a.E t-b.E t).toLinearMap x ((a.E t-b.E t) x) := by
  intro y
  change ⟪(a.E t-b.E t) x,y⟫=∫ u, ⟪x u,((a.E t-b.E t) y) u⟫ ∂area Ω
  rw [← L2.inner_def,ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    inner_sub_left,inner_sub_right,a.symmetric p ht,b.symmetric q ht]

end CNSAV.Domain
