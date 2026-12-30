import CNSAV.InterfacePatch

/-! Finite overlap and exact two-cell summation for a single interior edge bubble. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}
open scoped Classical
variable {D : Set Plane} {I : Set (Fin n)} {i₁ i₂ i₃ : Fin n} {k₁ k₂ k₃ : Fin 3}

/-- Sum over all elements when all but the two incidences give zero. -/
theorem Interface.incident_sum (a : Interface mesh i) (f : Fin n → ℝ)
    (hf : ∀ j, j ≠ a.left → j ≠ a.right → f j=0) :
    (∑ j, f j)=f a.left+f a.right := by
  have he : (∑ j ∈ ({a.left,a.right} : Finset _), f j)=∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    exact hf j hn.1 hn.2
  rw [← he,Finset.sum_pair a.ne]

/-- Pointwise finite-overlap bound for any vector contributions
supported in a two-ring patch, with no dependence on the mesh size. -/
theorem sparse_sq (mesh : Triangulation Ω n h A) (j : Fin n) (F : Fin n → Plane)
    (hf : ∀ i, i ∉ patch mesh j → F i=0) :
    ‖∑ i, F i‖^2 ≤ 16*∑ i, ‖F i‖^2 := by
  have he : ∑ i ∈ patch mesh j, F i=∑ i, F i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hn => hf i hn)
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (patch mesh j)
    (fun _ => (1:ℝ)) (fun i => ‖F i‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  refine hh.trans (mul_le_mul ?_ ?_ (by positivity) (by norm_num))
  · exact_mod_cast patch_card mesh j
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => sq_nonneg _)

end Mixed

end CNSAV.Domain
