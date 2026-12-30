import CNSAV.KernelCore

/-! The finite exponent of the full weak gradient on the plane and domination of each Cartesian factor by the tensor norm. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}

/-- Intrinsic fractional norm of the weak gradient of a plane velocity. -/
noncomputable def planeGradLow (r : ℝ) (y : Whole Plane) :=
  (fractionalClass Tensor volume r).size (wholeGradient y)

/-- Critical Lebesgue norm of the entire weak gradient tensor. -/
noncomputable def planeGradLp (r : ℝ) (y : Whole Plane) :=
  (eLpNorm (wholeGradient y) (index (1-r)) volume).toReal

/-- The two isometric column injections yield the full tensor estimate
with no assumption about the support of the weak derivative. -/
theorem tensor_lp (a : OrdinaryPlane r C) (hc : 0 ≤ C) (hr : 0 < r) (hy : y ∈ (wholeHigh r).space) :
    MemLp (wholeGradient y) (index (1-r)) volume ∧
    planeGradLp r y ≤ 2*C*planeGradLow r y := by
  let q := index (1-r)
  have he (j : Fin 2) : wholePartial j y ∈ (wholeLow r).space ∧
      (wholeLow r).size (wholePartial j y) ≤ planeGradLow r y :=
    fractional_contract (v := wholeGradient y) (r := r) (columnMap j) (column_bound j) hy.2
  have hm (j : Fin 2) := a.low _ (he j).1
  have hp (j : Fin 2) :
      eLpNorm ((injectColumn j).compLp (wholePartial j y)) q volume=
        eLpNorm (wholePartial j y) q volume := by
    apply eLpNorm_congr_norm_ae
    filter_upwards [(injectColumn j).coeFn_compLp (wholePartial j y)] with z hz
    rw [hz,injectColumn_norm]
  let v j := (injectColumn j).compLp (wholePartial j y)
  have hv (j) : MemLp (v j) q volume :=
    ⟨Lp.aestronglyMeasurable _,(hp j).trans_lt (hm j).1.2⟩
  have hid : v 0+v 1=wholeGradient y := column_identity _
  have hf := (hv 0).add (hv 1)
  have h₁ := (hf.ae_eq (Lp.coeFn_add (v 0) (v 1)).symm)
  rw [hid] at h₁
  refine ⟨h₁,?_⟩
  have hu : eLpNorm (wholeGradient y) q volume ≤
      eLpNorm (wholePartial 0 y) q volume+eLpNorm (wholePartial 1 y) q volume := by
    rw [← hid,eLpNorm_congr_ae (Lp.coeFn_add (v 0) (v 1)),← hp,← hp]
    exact eLpNorm_add_le (hv 0).1 (hv 1).1 (index_ge (by linarith))
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(hm 0).1.2.ne,(hm 1).1.2.ne⟩) hu
  rw [ENNReal.toReal_add (hm 0).1.2.ne (hm 1).1.2.ne] at h₂
  have h (j) : planeLp (1-r) (wholePartial j y) ≤ C*planeGradLow r y :=
    (hm j).2.trans (mul_le_mul_of_nonneg_left (he j).2 hc)
  exact h₂.trans ((add_le_add (h 0) (h 1)).trans_eq (by ring))

/-- Restrict the tensor to one Cartesian column at both critical
exponents used by the product estimate. -/
theorem partial_factors (hy : y ∈ (wholeHigh r).space)
    (hm : MemLp (wholeGradient y) (index (1-r)) volume) (j : Fin 2) :
    wholePartial j y ∈ (wholeLow r).space ∧
      (wholeLow r).size (wholePartial j y) ≤ planeGradLow r y ∧
      planeLp (1-r) (wholePartial j y) ≤ planeGradLp r y := by
  obtain ⟨h,he⟩ := fractional_contract (v := wholeGradient y) (r := r)
    (columnMap j) (column_bound j) hy.2
  refine ⟨h,he,ENNReal.toReal_mono hm.2.ne (eLpNorm_mono_ae ?_)⟩
  filter_upwards [(columnMap j).coeFn_compLp (wholeGradient y)] with z hz
  exact (congrArg norm hz).trans_le (column_bound j _)

end CNSAV.Domain
