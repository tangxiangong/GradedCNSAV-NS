import CNSAV.SpreadGradient
import CNSAV.PhysicalDifferences
import CNSAV.HessianColumn

/-! Reconstruction of tensor fractional and finite Lebesgue norms by columns. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}

/-- Inserting a column preserves finiteness and the Lebesgue norm. -/
theorem insert_finite (j : Fin 2) (hv : v ∈ finiteAt Ω Plane r) :
    (injectColumn j).compLp v ∈ finiteAt Ω Tensor r ∧
    normAt r ((injectColumn j).compLp v)=normAt r v := by
  have he : ∀ᵐ x ∂area Ω, ‖(injectColumn j).compLp v x‖=‖v x‖ := by
    filter_upwards [(injectColumn j).coeFn_compLp v] with x hx
    rw [hx,injectColumn_norm]
  refine ⟨(finiteAt_iff.mp hv).of_le (Lp.aestronglyMeasurable _) (he.mono fun _ e => e.le),?_⟩
  exact congrArg ENNReal.toReal (le_antisymm (eLpNorm_mono_ae (he.mono fun _ e => e.le))
    (eLpNorm_mono_ae (he.mono fun _ e => e.ge)))

/-- From the two fractional column memberships, recover the physical
gradient estimate at the Sobolev exponent, including finiteness. -/
theorem columns_finite (a : OrdinaryInterpolation Ω r C) (hr : 0 < r)
    (h : ∀ j, derivative Ω j u ∈ (sobolev Ω r).low.space) :
    grad Ω u ∈ finiteAt Ω Tensor (1-r) ∧
    normAt (1-r) (grad Ω u) ≤ normAt (1-r) (derivative Ω 0 u)+normAt (1-r) (derivative Ω 1 u) := by
  have ht (j) := insert_finite j (a.embedding _ (h j)).1
  have hf := (finiteAt Ω Tensor (1-r)).add_mem (ht 0).1 (ht 1).1
  have he := normAt_add (by linarith : 1-r ≤ 1) (ht 0).1 (ht 1).1
  rw [(ht 0).2,(ht 1).2] at he
  have hid : (injectColumn 0).compLp (derivative Ω 0 u)+
      (injectColumn 1).compLp (derivative Ω 1 u)=grad Ω u := columns_sum _
  rw [hid] at hf he
  exact ⟨hf,he⟩

/-- On the whole plane the column condition suffices for H^(1+r).
The tensor sum uses the exact injection of each weak derivative. -/
theorem whole_characterization (hx : x ∈ wholeFirst.space)
    (h : ∀ j, wholePartial j x ∈ (wholeLow r).space) :
    x ∈ (wholeHigh r).space ∧ (wholeHigh r).size x ≤
      ‖x‖+(wholeLow r).size (wholePartial 0 x)+(wholeLow r).size (wholePartial 1 x) := by
  let T := fractionalClass Tensor volume r
  have b (j) := fractional_contract (v := wholePartial j x) (r := r)
    (injectColumn j) (fun y => (injectColumn_norm j y).le) (h j)
  have hid : (injectColumn 0).compLp (wholePartial 0 x)+
      (injectColumn 1).compLp (wholePartial 1 x)=wholeGradient x := column_identity _
  have hm := T.space.add_mem (b 0).1 (b 1).1
  have he := (T.add _ (b 0).1 _ (b 1).1).trans (add_le_add (b 0).2 (b 1).2)
  rw [hid] at hm he
  rw [add_assoc]
  exact ⟨⟨hx,hm⟩,add_le_add le_rfl he⟩

end CNSAV.Domain
