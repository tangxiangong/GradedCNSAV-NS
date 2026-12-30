import CNSAV.RTNormalBalance
import CNSAV.RTPiola

/-! Changing the common orientation and summing the projected physical boundary traces. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e k : Fin n × Fin 3} {V : Fin n → Plane → ℝ}

/-- Observation on the parameter of occurrence `d` against the physical
normal of occurrence `e`. This separates orientation from outward direction. -/
noncomputable def observe (mesh : Triangulation Ω n h A) (f : Plane → Plane)
    (d e : Fin n × Fin 3) (t : ℝ) :=
  ⟪f (param mesh d t),outward mesh e⟫

/-- Each unprojected scalar observation is continuous. -/
theorem observe_continuous (mesh : Triangulation Ω n h A) (hf : Continuous f)
    (d e : Fin n × Fin 3) : Continuous (observe mesh f d e) :=
  (hf.comp (param_continuous _ _)).inner continuous_const

/-- With a common orientation the affine fits sum to zero at every
parameter. This argument commutes the finite sum with the scalar kernel. -/
theorem sum_fit (mesh : Triangulation Ω n h A) (hf : Continuous f)
    (hz : ∀ x ∉ Ω.region, f x=0) (d : Fin n × Fin 3) (s : ℝ) :
    (∑ e ∈ incident mesh d, fit (observe mesh f d e) s)=0 := by
  rcases balance mesh d hf hz with h|h
  · have hi (e) (_ : e ∈ incident mesh d) :=
      ((kernel_continuous s).mul (observe_continuous mesh hf d e)).intervalIntegrable
        (μ := volume) 0 1
    unfold fit
    rw [← intervalIntegral.integral_finset_sum hi]
    simp only [observe,← Finset.mul_sum,← inner_sum,h,inner_zero_right,mul_zero,
      intervalIntegral.integral_zero]
  · apply Finset.sum_eq_zero
    intro e _
    apply fit_zero
    intro t ht
    rw [observe,h _ ht,inner_zero_left]

/-- Weighted projected trace expressed in a fixed orientation. -/
noncomputable def projected (mesh : Triangulation Ω n h A) (f : Plane → Plane)
    (φ : Plane → ℝ) (d e : Fin n × Fin 3) (s : ℝ) :=
  φ (param mesh d s)*fit (observe mesh f d e) s

/-- The weighted flux integral is invariant under reversal. The sign of
the outward normal remains that of the actual element throughout. -/
theorem common_orientation (hf : Continuous f) (φ : Plane → ℝ) (he : e ∈ incident mesh d) :
    edgeFlux (mesh.elem e.1) (fun x => φ x • interpolant (mesh.elem e.1) f x) e.2=
      ∫ s in (0:ℝ)..1, projected mesh f φ d e s := by
  unfold edgeFlux
  simp_rw [real_inner_smul_left,projected_flux _ hf]
  change (∫ s in (0:ℝ)..1, projected mesh f φ e e s)=_
  rcases orientations he with h|h
  · unfold projected observe
    rw [h]
  · have hu : observe mesh f e e=fun t => observe mesh f d e (1-t) := by
      funext t
      simp only [observe,h]
    have hp (s) : projected mesh f φ e e s=projected mesh f φ d e (1-s) := by
      rw [projected,h,hu,reverse,projected]
    simp_rw [hp]
    simp

/-- Every physical edge class contributes zero against an arbitrary
continuous scalar, even if neither individual projected trace is zero. -/
theorem cancel_class (mesh : Triangulation Ω n h A) (hf : Continuous f)
    (hz : ∀ x ∉ Ω.region, f x=0) (hφ : Continuous φ) (d : Fin n × Fin 3) :
    (∑ e ∈ incident mesh d,
      edgeFlux (mesh.elem e.1) (fun x => φ x • interpolant (mesh.elem e.1) f x) e.2)=0 := by
  have hi (e) (_ : e ∈ incident mesh d) :
      IntervalIntegrable (projected mesh f φ d e) volume 0 1 :=
    ((hφ.comp (param_continuous _ d)).mul
      (fit_continuous (observe_continuous mesh hf d e))).intervalIntegrable _ _
  rw [Finset.sum_congr rfl (fun _ he => common_orientation hf φ he),
    ← intervalIntegral.integral_finset_sum hi]
  simp only [projected,← Finset.mul_sum,sum_fit mesh hf hz,mul_zero,intervalIntegral.integral_zero]

/-- The full boundary contribution vanishes for every continuous scalar test. -/
theorem cancel_all (mesh : Triangulation Ω n h A) (hf : Continuous f)
    (hz : ∀ x ∉ Ω.region, f x=0) (hφ : Continuous φ) :
    (∑ i, ∑ j, edgeFlux (mesh.elem i)
      (fun x => φ x • interpolant (mesh.elem i) f x) j)=0 := by
  rw [← Fintype.sum_prod_type']
  exact sum_incident mesh _ (cancel_class mesh hf hz hφ)

end Raviart

end CNSAV.Domain
