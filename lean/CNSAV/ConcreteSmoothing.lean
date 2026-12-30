import CNSAV.ConcreteDilation

/-! Bounds for the normalized interior smoothing at scale ad on the given polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- The constants required by the mollification estimates involve
only the interior radius and one fixed compactly supported bump. -/
theorem convolution (B : Radii Ω) (hs : strong Ω ≤ bounded Ω)
    (h : 1+derivativeWeight density/B.a ≤ A) (h' : B.a ≤ A) :
    Convolution (planeMaps B) (fields hs) A := by
  have hpos (d) (hd : d ∈ Ioo (0:ℝ) (1/2)) := mul_pos B.pos hd.1
  have he (d) (hd : d ∈ Ioo (0:ℝ) (1/2)) (x) :
      (planeMaps B).moll d x=(scaled_density (hpos d hd)).mass x :=
    regularize_eq (hpos d hd) x
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro d hd x
    rw [he d hd]
    exact (scaled_density (hpos d hd)).contraction _
  · intro d hd x
    have hp := hpos d hd
    have a := scaled_density hp
    rw [he d hd]
    obtain ⟨hm,hg⟩ := a.gradient x
    refine ⟨hm,?_⟩
    rw [scaled_derivativeWeight hp] at hg
    change d*(‖a.mass x‖+‖wholeGradient (a.mass x)‖) ≤ _
    apply (mul_le_mul_of_nonneg_left (add_le_add (a.contraction _) hg) hd.1.le).trans
    have ht := hd.1
    have hb := B.pos
    rw [show d*(‖x‖+(B.a*d)⁻¹*derivativeWeight density*‖x‖) =
      (d+derivativeWeight density/B.a)*‖x‖ by field_simp]
    exact mul_le_mul_of_nonneg_right (by linarith [hd.2]) (norm_nonneg _)
  · intro d hd x hx
    have a := scaled_density (hpos d hd)
    rw [he d hd]
    have ht := a.first hx
    rw [a.weight_one,one_mul] at ht
    exact ht
  · intro d hd x hx
    rw [he d hd]
    have hp := hpos d hd
    apply ((scaled_density hp).first_difference first_core hp hx).trans
    exact mul_le_mul (mul_le_mul_of_nonneg_right h' hd.1.le)
      (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
      (hp.le.trans (mul_le_mul_of_nonneg_right h' hd.1.le))
  · intro x hx _
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (localize_first Ω hx).2
  · intro x ρ hρ
    obtain ⟨y,hy,hxy⟩ := plane_dense x ρ hρ
    exact ⟨y,smooth_subset_first hy,hxy⟩

end CNSAV.Domain
