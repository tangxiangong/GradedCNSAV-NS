import CNSAV.SupConvolution
import CNSAV.CompactMollification
import CNSAV.CartesianAction
import CNSAV.LiftVariation

/-! Explicit simultaneous strong approximations on the physical zero extensions in the product proof. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
open Potential
variable {B : Radii Ω}

/-- Simultaneous approximation of a zero extension in the upper
space, the supremum bound, the multiplier norm, and each differentiated
factor. All approximants use one and the same probability kernel. -/
structure Mollified (r : ℝ) (x : Whole Plane) : Prop where
  /-- The original field has the claimed upper regularity. -/
  high : x ∈ (wholeHigh r).space
  /-- The original essential supremum is finite. -/
  bounded : MemLp x ⊤ volume
  /-- The Fourier product rule is applied only to compact smooth
  representatives, including the differentiated factors. -/
  smooth : ∀ s : ℝ, 0 < s → regularize Plane s x ∈ planeSmooth ∧
    planeLp 0 (regularize Plane s x) ≤ planeLp 0 x ∧
    ∀ j, wholePartial j (regularize Plane s x)=regularize Plane s (wholePartial j x) ∧
      wholePartial j (regularize Plane s x) ∈ planeSmooth
  /-- Strong convergence of the upper norm. -/
  limit : Tendsto (fun s => (wholeHigh r).size (regularize Plane s x-x)) (𝓝[>] 0) (𝓝 0)
  /-- The potential norm converges to the completed multiplier norm. -/
  multiplier : ∀ z, Lifts r x z →
    Tendsto (fun s => (potentials r).potential r (regularize Plane s x)) (𝓝[>] 0) (𝓝 (planeLp r z))
  /-- All differentiated factors converge in the lower Sobolev space. -/
  partials : ∀ j, Tendsto (fun s =>
    (wholeLow r).size (wholePartial j (regularize Plane s x)-wholePartial j x)) (𝓝[>] 0) (𝓝 0)

/-- Mollify an actual zero extension at all positive radii. No
boundary regularity beyond that needed for the extension is used. -/
theorem mollified_spread (hr : r ∈ Ioo (0:ℝ) 1) (p : SmoothPotential r C) (hc : 0 ≤ C)
    (hx : spread Ω Plane u ∈ (wholeHigh r).space) (hu : u ∈ bounded Ω) :
    Mollified r (spread Ω Plane u) := by
  let x := spread Ω Plane u
  have hb := spread_bounded hu
  have h (s : ℝ) (hs : 0 < s) : regularize Plane s x ∈ planeSmooth :=
    regularize_compact hs (compact_spread u)
  refine ⟨hx,hb,?_,Upper.regular_high hr hx,?_,?_⟩
  · intro s hs
    refine ⟨h _ hs,?_,fun j => ⟨Upper.regular_partial hx.1 hs j,
      Upper.partial_smooth (h _ hs) j⟩⟩
    rw [regularize_eq hs]
    exact ((scaled_density hs).sup_contract hb).2
  · intro z hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := (regularize_first hx.1).const_mul C
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Real.norm_eq_abs]
    exact hz.core_variation p hc hr hx.1 (h _ hs)
  intro j
  apply (Upper.regular_low hr (Upper.partial_low hx j).1).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Upper.regular_partial hx.1 (show 0 < s from hs)]

end CNSAV.Domain
