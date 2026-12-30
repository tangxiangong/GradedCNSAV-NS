import CNSAV.SpreadGradient

/-! Compactly supported smooth representatives and their full-plane derivatives. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}

/-- Smooth compactly supported mass fields, viewed as equivalence classes. -/
noncomputable def planeSmooth : Submodule ℝ (Whole Plane) :=
  linearClass (fun x => ∃ f : Plane → Plane, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    x =ᵐ[volume] f)
    ⟨0,contDiff_const,HasCompactSupport.zero,Lp.coeFn_zero _ _ _⟩ (by
      rintro x y ⟨f,hf,hc,hx⟩ ⟨g,hg,hd,hy⟩ a
      refine ⟨f+a • g,hf.add (contDiff_const.smul hg),hc.add (show HasCompactSupport (a • g) from
        HasCompactSupport.smul_left (f := fun _ => a) hd),?_⟩
      exact (Lp.coeFn_add x (a • y)).trans (hx.add ((Lp.coeFn_smul a y).trans
        (hy.const_smul a))))

/-- The classical Jacobian of a smooth vector field is smooth. -/
theorem smooth_jacobian (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (jacobian f) :=
  (contDiff_piLp _).mpr (fun ⟨i,j⟩ => (contDiff_piLp _).mp
    ((hf.fderiv_right (by simp)).clm_apply (contDiff_const (c := axis j))) i)

/-- The Jacobian has compact support if the field does. -/
theorem compact_jacobian (hc : HasCompactSupport f) : HasCompactSupport (jacobian f) := by
  refine IsCompact.of_isClosed_subset hc (isClosed_tsupport _) ?_
  refine (support_under (f := fderiv ℝ f) ?_).trans (tsupport_fderiv_subset ℝ)
  intro z he
  ext ⟨i,j⟩
  simp [he]

/-- A classical Jacobian lying in the mass space realizes the
distributional gradient of a smooth representative. -/
theorem classical_gradient (hf : ContDiff ℝ ∞ f) (he : x =ᵐ[volume] f)
    (hg : G =ᵐ[volume] jacobian f) : WholeGrad x G := by
  intro i j
  apply (classical_partial ((contDiff_piLp _).mp hf i) (axis j)).congr
  · exact he.symm.mono fun _ e => congrArg (fun a : Plane => a i) e
  · filter_upwards [hg] with t ht
    rw [ht,jacobian_apply,component_derivative hf]

/-- Identify the gradient of a compactly supported smooth representative
with the corresponding L² weak derivative on the entire plane. -/
theorem smooth_first (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (he : x =ᵐ[volume] f) :
    x ∈ wholeFirst.space ∧ wholeGradient x =ᵐ[volume] jacobian f := by
  have h : MemLp (jacobian f) 2 volume :=
    (smooth_jacobian hf).continuous.memLp_of_hasCompactSupport (compact_jacobian hc)
  have hg := classical_gradient hf he h.coeFn_toLp
  refine ⟨⟨_,hg⟩,?_⟩
  rw [wholeGradient,whole_graph.eval hg]
  exact h.coeFn_toLp

/-- Smooth compact tests belong to the whole-plane H¹ domain. -/
theorem smooth_subset_first : planeSmooth ≤ wholeFirst.space := by
  rintro _ ⟨_,hf,hc,he⟩
  exact (smooth_first hf hc he).1

end CNSAV.Domain
