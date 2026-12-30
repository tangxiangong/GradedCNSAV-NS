import CNSAV.EndpointBudget
import CNSAV.FractionalColumns
import CNSAV.PolygonEstimates

/-! Finite-exponent interpolation in the physical mass, gradient and strong norms. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
open Scale
variable {t P : ℝ}

/-- Cost of the endpoint integral, norm equivalence and critical embedding
at order r. There is no shape constant or discretization parameter. -/
noncomputable def interpolationCost (r C : ℝ) :=
  C^2*Real.sqrt (2*normal r)

/-- The finite Lebesgue bound on the unrestricted first-order space,
with membership at both intermediate orders made explicit. -/
theorem OrdinaryInterpolation.finite_bound (a : OrdinaryInterpolation Ω r C)
    (hc : 0 ≤ C) (hr : r ∈ Ioo (0:ℝ) 1) (hu : u ∈ first Ω) :
    u ∈ (sobolev Ω r).low.space ∧ u ∈ finiteAt Ω Plane (1-r) ∧
      normAt (1-r) u ≤ interpolationCost r C*‖u‖^(1-r)*(firstNorm u)^r := by
  by_cases he : u=0
  · subst u
    refine ⟨Submodule.zero_mem _,Submodule.zero_mem _,?_⟩
    simp only [norm_zero,Real.zero_rpow (sub_pos.mpr hr.2).ne',mul_zero,zero_mul]
    exact (a.embedding _ (Submodule.zero_mem _)).2.trans_eq (by rw [ClassNorm.zero,mul_zero])
  have hm := norm_pos_iff.mpr he
  have hM : 0 < firstNorm u := hm.trans_le (le_add_of_nonneg_right (norm_nonneg _))
  let L := lowCouple (sobolev Ω r)
  have h₀ (d : ℝ) : L.key u d ≤ ‖u‖^2 := by
    refine (L.trial_le u L.high.zero_mem d).trans_eq ?_
    change ‖u-0‖^2+d^2*firstNorm (0 : Velocity Ω)^2=_
    simp [firstNorm]
  have h₁ (d : ℝ) : L.key u d ≤ d^2*(firstNorm u)^2 := by
    refine (L.trial_le u (z := u) hu d).trans_eq ?_
    change ‖u-u‖^2+d^2*firstNorm u^2=_
    simp
  obtain ⟨hh,hb⟩ := a.lower _ _ (by positivity) (Couple.endpoint hr hm hM h₀ h₁)
  obtain ⟨hg,hd⟩ := a.embedding _ hh
  exact ⟨hh,hg,hd.trans ((mul_le_mul_of_nonneg_left hb hc).trans_eq (by
    unfold interpolationCost; ring))⟩

/-- Poincaré removes the mass term from the upper endpoint for zero-trace
fields. The parameter t is the reciprocal index of the Lebesgue norm. -/
theorem OrdinaryInterpolation.gagliardo (a : OrdinaryInterpolation Ω (1-t) C)
    (hc : 0 ≤ C) (ht : t ∈ Ioo (0:ℝ) 1) (p : Poincare Ω P) (hp : 0 ≤ P) :
    Gagliardo Ω t (interpolationCost (1-t) C*(1+P)^(1-t)) := by
  intro u hu
  have hr : 1-t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  obtain ⟨_,hf,he⟩ := a.finite_bound hc hr (dir_first Ω hu)
  rw [sub_sub_cancel] at hf he
  refine ⟨hf,he.trans ?_⟩
  have hc' : 0 ≤ interpolationCost (1-t) C := by unfold interpolationCost; positivity
  have h := Real.rpow_le_rpow ((firstClass Ω).nonneg _) (p.first hu) hr.1.le
  rw [Real.mul_rpow (by positivity) (norm_nonneg _)] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ interpolationCost (1-t) C*‖u‖^t)).trans_eq (by ring)

end CNSAV.Domain
