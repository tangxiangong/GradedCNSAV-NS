import CNSAV.RedChildren

/-! Coverage of the closed parent simplex by the four affine half-scale charts. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
open Fan
namespace Red

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}
variable {h A : ℝ} {n : ℕ} {m : Triangulation Ω n h A}
    {k l : Option (Fin 3)} {f : Plane → ℝ} {a₀ b₀ : Option Plane}

/-- Each point of the reference simplex lies in a corner when one of its
barycentric coordinates is at least one half, and in the middle otherwise. -/
theorem locate (hx : x ∈ reference) :
    ∃ k, ∃ y ∈ reference, ratio k • y+offset k=x := by
  obtain ⟨hx,hy,hz⟩ := (reference_iff _).mp hx
  suffices ∃ k, (ratio k)⁻¹ • (x-offset k) ∈ reference by
    obtain ⟨k,hk⟩ := this
    exact ⟨k,_,hk,by rw [smul_inv_smul₀ (ratio_ne k),sub_add_cancel]⟩
  by_cases h : x 0+x 1 ≤ 1/2
  · refine ⟨some 0,?_⟩
    norm_num [reference_iff,ratio,offset,vertex,axis,PiLp.smul_apply]
    repeat' first | constructor | linarith
  by_cases h₁ : 1/2 ≤ x 0
  · refine ⟨some 1,?_⟩
    norm_num [reference_iff,ratio,offset,vertex,axis,PiLp.smul_apply]
    repeat' first | constructor | linarith
  by_cases h₂ : 1/2 ≤ x 1
  · refine ⟨some 2,?_⟩
    rw [show offset (some 2)=(1/2:ℝ) • axis 1 from rfl]
    norm_num [reference_iff,ratio,offset,vertex,axis,PiLp.smul_apply]
    repeat' first | constructor | linarith
  refine ⟨none,?_⟩
  norm_num [reference_iff,ratio,offset,vertex,axis,PiLp.smul_apply]
  repeat' first | constructor | linarith

/-- Physical cell coverage including the closed interfaces. -/
theorem covers (hx : x ∈ T.cell) : ∃ k, x ∈ (child T k).cell := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨k,y,hy,rfl⟩ := locate hz
  exact ⟨k,y,hy,at_parent T k y⟩

end Red

end CNSAV.FEM
