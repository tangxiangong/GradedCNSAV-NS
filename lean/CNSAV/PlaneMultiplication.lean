import CNSAV.PlaneSmooth
import CNSAV.TensorAction

/-! Component multiplication of bounded L² fields on the plane, including its representative and endpoint bound. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}

/-- Whole-space Lebesgue measurement at doubled reciprocal exponent t. -/
noncomputable def planeLp (t : ℝ) (x : Whole Plane) : ℝ :=
  (eLpNorm x (index t) volume).toReal

/-- The L∞ inclusion graph on the intersection L² ∩ L∞. -/
theorem whole_inclusion :
    Graph (fun (x : Whole Plane) (z : Lp Plane ⊤ (volume : Measure Plane)) =>
      z =ᵐ[volume] x) where
  zero := (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  combine x y a b hx hy c := (Lp.coeFn_add a (c • b)).trans ((hx.add
    ((Lp.coeFn_smul c b).trans ((hy.const_smul c).trans (Lp.coeFn_smul c y).symm))).trans
      (Lp.coeFn_add x (c • y)).symm)
  unique _ _ _ h k := Lp.ext (h.trans k.symm)

/-- Component j of the left input scales the right vector. -/
noncomputable def componentAction (j : Fin 2) : Plane →L[ℝ] Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.lsmul ℝ ℝ).comp (EuclideanSpace.proj j)

/-- The bilinear extension of component multiplication. All applications
require an essentially bounded first argument. -/
noncomputable def componentMul (j : Fin 2) : Whole Plane →ₗ[ℝ] Whole Plane →ₗ[ℝ] Whole Plane :=
  let b := (componentAction j).holderL (volume : Measure Plane) ⊤ 2 2
  LinearMap.mk₂ ℝ (fun x y => b (whole_inclusion.map x) y)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

/-- The product has the desired representative on its natural domain. -/
theorem componentMul_ae (hx : MemLp x ⊤ volume) (y : Whole Plane) (j : Fin 2) :
    componentMul j x y =ᵐ[volume] (fun z => x z j • y z) := by
  have he := (componentAction j).coeFn_holder (r := 2) (whole_inclusion.map x) y
  refine he.trans ?_
  filter_upwards [whole_inclusion.spec (x := x) ⟨_,hx.coeFn_toLp⟩] with t ht
  exact congrArg (fun a : Plane => a j • y t) ht

/-- A bounded first factor costs its essential supremum in L². -/
theorem componentMul_bound (hx : MemLp x ⊤ volume) (y : Whole Plane) (j : Fin 2) :
    ‖componentMul j x y‖ ≤ planeLp 0 x*‖y‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [componentMul_ae hx y j,enorm_ae_le_eLpNormEssSup x volume] with t ht he
  rw [ht,norm_smul]
  refine mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ _).trans ?_) (norm_nonneg _)
  rw [planeLp,index_zero,eLpNorm_exponent_top]
  simpa using ENNReal.toReal_mono (show eLpNormEssSup x volume ≠ ⊤ from hx.2.ne) he

/-- The essential supremum is subadditive on bounded plane fields. -/
theorem planeLp_add (hx : MemLp x ⊤ volume) (hy : MemLp y ⊤ volume) :
    planeLp 0 (x+y) ≤ planeLp 0 x+planeLp 0 y := by
  simp only [planeLp,index_zero,eLpNorm_congr_ae (Lp.coeFn_add x y)]
  rw [← ENNReal.toReal_add hx.2.ne hy.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx.2.ne,hy.2.ne⟩)
    (eLpNorm_add_le hx.1 hy.1 le_top)

/-- Compact smooth plane fields satisfy every required integrability condition. -/
theorem smooth_memLp (hx : x ∈ planeSmooth) (p : ℝ≥0∞) : MemLp x p volume := by
  obtain ⟨_,hf,hc,he⟩ := hx
  exact (hf.continuous.memLp_of_hasCompactSupport hc).ae_eq he.symm

/-- On the compact smooth core the component product is smooth and compactly supported. -/
theorem smooth_componentMul (hx : x ∈ planeSmooth) (hy : y ∈ planeSmooth) (j : Fin 2) :
    componentMul j x y ∈ planeSmooth := by
  have h := componentMul_ae (smooth_memLp hx ⊤) y j
  obtain ⟨f,hf,_,he⟩ := hx
  obtain ⟨k,hk,hc,hu⟩ := hy
  have hd : ContDiff ℝ ∞ (fun t => f t j • k t) :=
    ((contDiff_piLp _).mp hf j).smul hk
  have hs : HasCompactSupport (fun t => f t j • k t) :=
    HasCompactSupport.smul_left (f := fun t => f t j) hc
  refine ⟨_,hd,hs,h.trans ?_⟩
  filter_upwards [he,hu] with t ht he
  rw [ht,he]

end CNSAV.Domain
