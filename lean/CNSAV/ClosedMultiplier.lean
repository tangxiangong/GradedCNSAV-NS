import CNSAV.LiftDifference

/-! The inhomogeneous Bessel operator on the plane as the graph closure of the smooth Fourier formula in H^r × L². -/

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

/-- Strong graph closure, defined independently of all embedding
constants. The multiplier is applied literally on the smooth core. -/
def Lifts (r : ℝ) (v w : Whole Plane) :=
  v ∈ (wholeLow r).space ∧ ∃ f g : ℕ → Whole Plane, (∀ n, CorePair r (f n) (g n)) ∧
    Tendsto (fun n => (wholeLow r).size (f n-v)) atTop (𝓝 0) ∧
    Tendsto g atTop (𝓝 w)

/-- Every original Fourier pair belongs to the closure. -/
theorem CorePair.lifts (h : CorePair r v w) (hs : planeSmooth ≤ (wholeLow r).space) : Lifts r v w := by
  refine ⟨hs h.1,fun _ => v,fun _ => w,fun _ => h,?_,tendsto_const_nhds⟩
  simp only [sub_self,ClassNorm.zero]
  exact tendsto_const_nhds

/-- The upper smooth potential estimate controls differences of
lifted outputs by the ordinary difference norm of the inputs. -/
theorem CorePair.distance (p : SmoothPotential r C) (hr : r/2 ≤ 1)
    (h₁ : CorePair r v₁ w₁) (h₂ : CorePair r v₂ w₂) :
    dist w₁ w₂ ≤ C*(wholeLow r).size (v₁-v₂) := by
  have h := h₁.sub h₂ hr
  rw [dist_eq_norm,h.mass]
  exact (p.equivalence _ h.1).2.2

/-- The L² representatives in the smooth graph exist for every
smooth input by the explicit spectral estimate. -/
theorem core_output (p : SmoothPotential r C) (hv : v ∈ planeSmooth) :
    ∃ w, CorePair r v w := by
  have h := (p.equivalence _ hv).1
  exact ⟨h.toLp _,hv,h.coeFn_toLp⟩

/-- The images of any H^r approximating sequence form a Cauchy
sequence in L². The bound precedes the choice of approximation. -/
theorem cauchy_output (p : SmoothPotential r C) (hr : r/2 ≤ 1)
    (hc : 0 ≤ C) (hs : planeSmooth ≤ (wholeLow r).space)
    (hv : v ∈ (wholeLow r).space) (hf : ∀ n, CorePair r (F₁ n) (G₁ n))
    (ht : Tendsto (fun n => (wholeLow r).size (F₁ n-v)) atTop (𝓝 0)) :
    CauchySeq G₁ := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hu := ht.const_mul C
  rw [mul_zero] at hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N,fun i hi j hj => ?_⟩
  have he := (wholeLow r).sub ((wholeLow r).space.sub_mem (hs (hf i).1) hv)
    ((wholeLow r).space.sub_mem (hs (hf j).1) hv)
  rw [sub_sub_sub_cancel_right] at he
  apply ((hf i).distance p hr (hf j)).trans_lt
  apply (mul_le_mul_of_nonneg_left he hc).trans_lt
  rw [mul_add]
  exact (add_lt_add (hN i hi) (hN j hj)).trans_eq (add_halves ε)

/-- The smooth two-sided L² estimates supply an output throughout
the intrinsic H^r class. -/
theorem exists_lift (p : SmoothPotential r C) (hr : r/2 ≤ 1)
    (hc : 0 ≤ C) (hs : planeSmooth ≤ (wholeLow r).space)
    (core : Core (wholeLow r) planeSmooth) (hv : v ∈ (wholeLow r).space) :
    ∃ w, Lifts r v w := by
  obtain ⟨f,hf,ht⟩ := core v hv
  choose g hg using fun n => core_output p (hf n)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (cauchy_output p hr hc hs hv hg ht)
  exact ⟨w,hv,f,g,hg,ht,hw⟩

end Potential

end CNSAV.Domain
