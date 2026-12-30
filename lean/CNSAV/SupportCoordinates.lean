import CNSAV.SupportingFace

/-! Coordinates along a supporting line and an admissible rotation about an exposed vertex. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- A transverse coordinate is injective on each level of L. -/
def Transverse (L H : Plane →L[ℝ] ℝ) := ∀ x y, L x=L y → H x=H y → x=y

/-- Coordinate expansion of any real linear functional on the plane. -/
theorem expand (L : Plane →L[ℝ] ℝ) (x : Plane) :
    L x=x 0*L (axis 0)+x 1*L (axis 1) := by
  nth_rw 1 [← axis_expansion x]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

/-- Choose a coordinate along a supporting line, and a unit increment
in that coordinate which does not change the supporting height. -/
theorem transverse (hc : L c < L p) :
    ∃ (H : Plane →L[ℝ] ℝ) (v : Plane), Transverse L H ∧ L v=0 ∧ H v=1 := by
  by_cases h : L (axis 0)=0
  · have h' : L (axis 1) ≠ 0 := by
      intro he
      simp [expand L c,expand L p,h,he] at hc
    refine ⟨EuclideanSpace.proj 0,axis 0,?_,h,by simp [axis]⟩
    intro x y hx hy
    simp only [expand L x,expand L y,h,mul_zero,zero_add] at hx
    ext i
    fin_cases i
    · exact hy
    · exact mul_right_cancel₀ h' hx
  · refine ⟨EuclideanSpace.proj 1,axis 1-(L (axis 1)/L (axis 0)) • axis 0,?_,?_,?_⟩
    · intro x y hx hy
      change x 1=y 1 at hy
      rw [expand L x,expand L y,hy] at hx
      ext i
      fin_cases i
      · exact mul_right_cancel₀ h (add_right_cancel hx)
      · exact hy
    · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ h,sub_self]
    · simp [axis]

/-- Pivoting a support about the point p without moving its height
relative to the interior point c. -/
theorem pivot (hc : L c < L p) (hi : c ∈ interior K) :
    ∃ H : Plane →L[ℝ] ℝ, H c=H p ∧ ∃ x ∈ K, H p < H x := by
  obtain ⟨J,v,_,hv,h⟩ := transverse hc
  let a := (J p-J c)/(L p-L c)
  let H := J-a • L
  have he : H c=H p := by
    have hd : a*(L p-L c)=J p-J c := div_mul_cancel₀ _ (sub_pos.mpr hc).ne'
    simp only [H,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    linarith only [hd]
  have hh : H v=1 := by
    simp [H,hv,h]
  have ht : Tendsto (fun t : ℝ => c+t • v) (𝓝[>] 0) (𝓝 c) := by
    have hu : Continuous (fun t : ℝ => c+t • v) := by fun_prop
    simpa using (hu.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht₀,hm⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, c+t • v ∈ K from ht (mem_interior_iff_mem_nhds.mp hi))).exists
  refine ⟨H,he,c+t • v,hm,?_⟩
  rw [map_add,map_smul,smul_eq_mul,he,hh,mul_one]
  exact lt_add_of_pos_right _ ht₀

end Fan

end CNSAV.FEM
