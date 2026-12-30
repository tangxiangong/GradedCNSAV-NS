import CNSAV.RTEdgeIsolation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Cancellation of all physical normals on an interior edge and the no-slip boundary alternative. -/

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

/-- The parameter maps are continuous up to and beyond both vertices. -/
theorem param_continuous (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3) :
    Continuous (param mesh d) := (mesh.elem d.1).point_continuous _

/-- A bump at one interior point of the relative edge interior gives a
strictly positive coefficient in the isolated normal identity. -/
theorem positive_weight (ht : t ∈ Ioo (0:ℝ) 1) (he : param mesh d t ∈ Ω.region) :
    ∃ φ, TestOn Ω.region φ ∧ 0 < weight mesh d φ := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds he)
  let β : ContDiffBump (param mesh d t) := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨β,⟨β.contDiff,β.hasCompactSupport,?_⟩,?_⟩
  · rw [β.tsupport_eq]
    exact (closedBall_subset_ball (show r/2 < r by linarith)).trans hh
  · apply intervalIntegral.integral_pos zero_lt_one
    · exact ((continuous_id'.mul (continuous_const.sub continuous_id')).mul
        (β.continuous.comp (param_continuous _ _))).continuousOn
    · intro u hu
      exact mul_nonneg (mul_nonneg hu.1.le (sub_nonneg.mpr hu.2)) β.nonneg
    · refine ⟨t,Ioo_subset_Icc_self ht,?_⟩
      exact mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2))
        (by rw [β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)]; exact one_pos)

/-- Vector normal balance on the full incidence class. The result follows
from the glued derivative theorem and covers either sign of every frame. -/
theorem interior_normal (ht : t ∈ Ioo (0:ℝ) 1) (he : param mesh d t ∈ Ω.region) :
    ∑ e ∈ incident mesh d, outward mesh e=0 := by
  obtain ⟨φ,hφ,hp⟩ := positive_weight ht he
  let w := ∑ e ∈ incident mesh d, outward mesh e
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp (isolate mesh d hφ w)).resolve_right hp.ne')

/-- On a class where the geometry does not force cancellation, the no-slip
representative is zero on the entire edge, including both endpoints. -/
theorem balance (mesh : Triangulation Ω n h A) (d : Fin n × Fin 3)
    (hf : Continuous f) (hz : ∀ x ∉ Ω.region, f x=0) :
    (∑ e ∈ incident mesh d, outward mesh e)=0 ∨
    ∀ t ∈ Icc (0:ℝ) 1, f (param mesh d t)=0 := by
  by_cases h : ∃ t ∈ Ioo (0:ℝ) 1, param mesh d t ∈ Ω.region
  · obtain ⟨t,ht,he⟩ := h
    exact Or.inl (interior_normal ht he)
  right
  have he : EqOn (f ∘ param mesh d) (fun _ => 0) (Ioo (0:ℝ) 1) :=
    fun t ht => hz _ (fun hh => h ⟨t,ht,hh⟩)
  have hc := he.closure (hf.comp (param_continuous _ _)) continuous_const
  rwa [closure_Ioo zero_lt_one.ne] at hc

end Raviart

end CNSAV.Domain
