import CNSAV.RTEdgeHats
import CNSAV.RTGaussSum

/-! Testing the glued flux identity with a vertex-hat product isolates an entire edge class. -/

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

/-- The scalar multiple obtained by integrating a smooth test times
the product of the endpoint hats along the selected physical edge. -/
noncomputable def weight (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3)
    (φ : Plane → ℝ) :=
  ∫ t in (0:ℝ)..1, t*(1-t)*φ (param mesh d t)

/-- The scalar multiple is unchanged by reversing the parametrization. -/
theorem weight_eq (he : e ∈ incident mesh d) (φ : Plane → ℝ) :
    weight mesh e φ=weight mesh d φ := by
  unfold weight
  rcases orientations he with hh|hh
  · rw [hh]
  · rw [hh]
    simpa [mul_comm] using intervalIntegral.integral_comp_sub_left
      (a := (0:ℝ)) (b := 1) (fun t => t*(1-t)*φ (param mesh d t)) 1

/-- The two hats pick out exactly the required incident edges in the
global sum. There is no boundary condition on either hat separately. -/
theorem isolate (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3)
    (ht : TestOn Ω.region φ) (w : Plane) :
    ⟪w,∑ e ∈ incident mesh d, outward mesh e⟫ * weight mesh d φ=0 := by
  classical
  let U := initial mesh d
  let Z := terminal mesh d
  let P i := (hat mesh U i*hat mesh Z i)*φ
  let p := (mesh.vertexField (marker U)*mesh.vertexField (marker Z))*φ
  have hs (i) : ContDiff ℝ ∞ (P i) :=
    ((hat_smooth _ _ _).mul (hat_smooth _ _ _)).mul ht.1
  have he (i) : EqOn p (P i) (mesh.elem i).cell := by
    intro x hx
    simp only [p,P,Pi.mul_apply,hat,mesh.vertexField_eq _ i hx]
  have hz (x) (hx : x ∉ Ω.region) : p x=0 :=
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hx (ht.2.2 h)))
  have hg := gauss_sum mesh hs he hz w
  let q (e : Fin n × Fin 3) := ∫ t in (0:ℝ)..1, P e.1 (param mesh e t)
  have hq (e) : q e=if e ∈ incident mesh d then weight mesh d φ else 0 := by
    by_cases h : e ∈ incident mesh d
    · rw [if_pos h,← weight_eq h]
      simp only [q,P,Pi.mul_apply,U,Z,hats_active h,weight]
    · rw [if_neg h]
      simp only [q,P,Pi.mul_apply,U,Z,hats_zero h,zero_mul,intervalIntegral.integral_zero]
  rw [inner_sum,Finset.sum_mul]
  refine Eq.trans ?_ hg
  change _=∑ e, ⟪w,outward mesh e⟫ * q e
  simp_rw [hq,mul_ite,mul_zero,← Finset.sum_filter]
  simp

end Raviart

end CNSAV.Domain
