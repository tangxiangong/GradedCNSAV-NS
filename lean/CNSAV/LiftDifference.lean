import CNSAV.CosineLift

/-! Subtraction of the real Bessel potentials of two compactly supported smooth representatives, with the equality on the entire plane. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
open scoped FourierTransform ComplexConjugate
namespace Potential
variable {x y z p t ξ : Plane} {a b c r s d A B C M : ℝ}
    {f g : SchwartzMap Plane ℂ} {φ ψ : Plane → ℝ} {v w : Whole Plane} {j : Fin 2}
variable {F H : Fin 2 → SchwartzMap Plane ℂ} {u : Plane → Plane} {i : Fin 2}
variable {v₁ v₂ w₁ w₂ : Whole Plane} {u₁ u₂ : Plane → Plane}
    {F₁ F₂ G₁ G₂ : ℕ → Whole Plane} {q : ℝ≥0∞}

/-- The cosine multiplier respects differences of real smooth fields.
All three inputs are initially represented only almost everywhere. -/
theorem lift_sub (hr : r/2 ≤ 1) (hv : v ∈ planeSmooth) (hw : w ∈ planeSmooth) :
    vectorLift r (v-w)=vectorLift r v-vectorLift r w := by
  obtain ⟨u,hu,ha,he⟩ := hv
  obtain ⟨z,hz,hb,hf⟩ := hw
  have h : (v-w : Whole Plane) =ᵐ[volume] u-z :=
    (Lp.coeFn_sub v w).trans (he.sub hf)
  funext x
  ext j
  have hh : ∀ t, (test hu ha j-test hz hb j) t=((u-z) t j : ℂ) := by
    intro t
    change (u t j : ℂ)-(z t j : ℂ)=_
    simp
  apply Complex.ofReal_injective
  change (vectorLift r (v-w) x j : ℂ)=((vectorLift r v x j-vectorLift r w x j : ℝ) : ℂ)
  rw [congrFun (lift_component r h j) x,scalar hr hh,Complex.ofReal_sub,vector hr hu ha he,
    vector hr hz hb hf,amplitude,map_sub,times,map_sub,back,map_sub]
  rfl

/-- A pair of measured input and lifted output on the smooth core. -/
def CorePair (r : ℝ) (v w : Whole Plane) :=
  v ∈ planeSmooth ∧ w =ᵐ[volume] vectorLift r v

/-- The smooth Fourier prescription is a graph under subtraction. -/
theorem CorePair.sub (hv : CorePair r v₁ w₁) (hw : CorePair r v₂ w₂) (hr : r/2 ≤ 1) :
    CorePair r (v₁-v₂) (w₁-w₂) := by
  refine ⟨planeSmooth.sub_mem hv.1 hw.1,?_⟩
  rw [lift_sub hr hv.1 hw.1]
  exact (Lp.coeFn_sub _ _).trans (hv.2.sub hw.2)

/-- Smooth output norms represent the Fourier potential norms exactly. -/
theorem CorePair.lp (h : CorePair r v w) (a : ℝ) :
    planeLp a w=(potentials r).potential a v :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h.2)

/-- At the L² endpoint the potential norm equals the physical mass. -/
theorem CorePair.mass (h : CorePair r v w) :
    ‖w‖=(potentials r).potential 1 v := by
  rw [← h.lp,planeLp,index_one,Lp.norm_def]

end Potential

end CNSAV.Domain
