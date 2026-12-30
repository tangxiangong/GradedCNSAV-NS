import CNSAV.PlaneSmooth

/-! Density of whole-plane H¹ in mass via the fundamental lemma of distributions. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}

/-- A plane field orthogonal to all smooth compactly supported tests
vanishes. The fundamental lemma applies component by component. -/
theorem plane_separate (hx : x ∈ planeSmoothᗮ) : x=0 := by
  have ht (i : Fin 2) : ∀ᵐ t ∂volume, x t i=0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (coordinate_local x i)
    intro φ hφ hc
    let f := fun t => φ t • axis i
    have hf : ContDiff ℝ ∞ f := hφ.smul contDiff_const
    have hk : HasCompactSupport f := by
      apply IsCompact.of_isClosed_subset hc (isClosed_tsupport _)
      exact support_under (by intro z hz; simp [f,hz])
    have hm : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hk
    have h := hx _ (show hm.toLp f ∈ planeSmooth from ⟨f,hf,hk,hm.coeFn_toLp⟩)
    rw [← h,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with t he
    rw [he]
    simp [f,real_inner_smul_left,axis,EuclideanSpace.inner_single_left]
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [ae_all_iff.mpr ht] with t h
  ext i
  exact h _

/-- Smooth compact approximation in L² with no assumption on the target. -/
theorem plane_dense (x : Whole Plane) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ y ∈ planeSmooth, ‖x-y‖ ≤ ρ := by
  have hc : planeSmooth.topologicalClosure=⊤ :=
    planeSmooth.topologicalClosure_eq_top_iff.mpr (planeSmoothᗮ.eq_bot_iff.mpr fun _ => plane_separate)
  have hx : x ∈ closure (planeSmooth : Set (Whole Plane)) :=
    show x ∈ planeSmooth.topologicalClosure by rw [hc]; exact Submodule.mem_top
  obtain ⟨y,hy,he⟩ := Metric.mem_closure_iff.mp hx ρ hρ
  rw [dist_eq_norm] at he
  exact ⟨y,hy,he.le⟩

end CNSAV.Domain
