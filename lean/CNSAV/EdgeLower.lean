import CNSAV.MixedWeights
import CNSAV.AreaLower
import CNSAV.PressureDifferential

/-! Quantitative spanning by the two edges at any chosen vertex, using the original affine shape coefficient. -/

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

/-- Bounds on the three increments from a fixed vertex bound both frame directions. -/
theorem directions (hi : ∀ j, ‖⟪g,node T j-node T l⟫‖ ≤ M) (j : Fin 2) :
    ‖⟪g,T.frame (axis j)⟫‖ ≤ 2*M := by
  have hv : T.map (axis j) ∈ range (node T) := by
    rw [node_range]
    exact ⟨_,by fin_cases j <;> simp [vertices,axis],rfl⟩
  obtain ⟨r,hr⟩ := hv
  have he : T.frame (axis j)=(node T r-node T l)-(node T 0-node T l) := by
    rw [hr,show node T 0=T.map 0 from rfl]
    simp [Triangle.map]
  rw [he,inner_sub_right]
  exact (norm_sub_le _ _).trans ((add_le_add (hi r) (hi 0)).trans_eq (two_mul M).symm)

/-- Transfer the two coordinate bounds through the inverse frame. -/
theorem span_bound (hs : T.Shape h A) (hM : 0 ≤ M)
    (hi : ∀ j, ‖⟪g,node T j-node T l⟫‖ ≤ M) : h*‖g‖ ≤ 4*A*M := by
  have hh := hs.pos
  have ha := zero_lt_one.trans_le hs.one
  have hb (y : Plane) : ‖⟪g,T.frame y⟫‖ ≤ 4*M*‖y‖ := by
    have hc (j : Fin 2) : ‖y j * ⟪g,T.frame (axis j)⟫‖ ≤ ‖y‖*(2*M) := by
      rw [norm_mul]
      exact mul_le_mul (PiLp.norm_apply_le _ _) (directions hi j) (norm_nonneg _) (norm_nonneg _)
    nth_rw 1 [← axis_expansion y]
    rw [map_add,map_smul,map_smul,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact (norm_add_le _ _).trans ((add_le_add (hc 0) (hc 1)).trans_eq (by ring))
  have hl : ‖g‖ ≤ 4*A*M/h := by
    rw [← AffinePressure.covector_norm]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    have ht := hb (T.frame.symm z)
    rw [T.frame.apply_symm_apply] at ht
    have hw := (T.frame.symm.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hs.inverse_frame (norm_nonneg _))
    exact ht.trans ((mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4*M)).trans_eq (by ring))
  rw [mul_comm]
  exact (le_div_iff₀ hh).mp hl

/-- Some directed edge captures the pressure slope with a uniform factor. -/
theorem large_increment (hs : T.Shape h A) (l : Fin 3) (g : Plane) :
    ∃ j, h^2*‖g‖^2 ≤ (4*A)^2*⟪g,node T j-node T l⟫^2 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖⟪g,node T j-node T l⟫‖) Finset.univ_nonempty
  have he := span_bound (g := g) (l := l) hs (norm_nonneg _) (fun r => hj r (Finset.mem_univ _))
  have hh := hs.pos
  refine ⟨j,?_⟩
  simpa only [mul_pow,Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (by positivity) he 2

end Mixed

end CNSAV.Domain
