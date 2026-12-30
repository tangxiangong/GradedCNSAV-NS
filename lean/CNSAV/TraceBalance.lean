import CNSAV.StreamNormals

/-! Cancellation of classical normal traces on each geometric face, in the physical edge measure. -/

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
namespace Conforming
open Domain.Mixed
variable {l : Level Ω A e} {a₁ : Fin 2}

open Domain.Raviart
variable {Y : Fin n → Plane → Plane} {P : Fin n → Plane → ℝ}
    {o o' : Fin n × Fin 3} {l₁ : Fin 3}

/-- Pointwise cancellation of strong normal traces. Interior faces use
the geometric normal identity and exterior faces vanish individually. -/
theorem NormalTraces.sum (hn : NormalTraces mesh Y) (o : Fin n × Fin 3)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (∑ o' ∈ incident mesh o, observe mesh (Y o'.1) o o' t)=0 := by
  by_cases h : ∃ s ∈ Ioo (0:ℝ) 1, param mesh o s ∈ Ω.region
  · obtain ⟨s,hs,hs'⟩ := h
    rw [Finset.sum_congr rfl (fun _ he => hn.shared _ _ he _ ht)]
    simp only [observe,← inner_sum,interior_normal hs hs',inner_zero_right]
  apply Finset.sum_eq_zero
  intro o' ho
  have hh (s) (hs : s ∈ Ioo (0:ℝ) 1) : param mesh o' s ∉ Ω.region := by
    rcases orientations ho with he|he
    · rw [he]
      exact fun hx => h ⟨s,hs,hx⟩
    rw [he]
    exact fun hx => h ⟨1-s,⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩,hx⟩
  obtain ⟨s,hs,he⟩ := other_side ho ht
  unfold observe
  rw [← he]
  exact hn.boundary o' hh _ hs

/-- Use the same edge parameter for every incident flux integral. -/
theorem normal_integral (ho : o' ∈ incident mesh o) (φ : Plane → ℝ) (Y : Fin n → Plane → Plane) :
    edgeFlux (mesh.elem o'.1) (fun x => φ x • Y o'.1 x) o'.2=
      ∫ t in (0:ℝ)..1, φ (param mesh o t)*observe mesh (Y o'.1) o o' t := by
  unfold edgeFlux
  simp_rw [real_inner_smul_left]
  change (∫ t in (0:ℝ)..1, φ (param mesh o' t)*observe mesh (Y o'.1) o' o' t)=_
  unfold observe
  rcases orientations ho with he|he
  · rw [he]
  rw [he]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun t => φ (param mesh o t)*⟪Y o'.1 (param mesh o t),outward mesh o'⟫) (1:ℝ)
    (a := 0) (b := 1)

/-- Sum of boundary terms in the broken Green formula, for a scalar
test continuous up to the boundary with arbitrary boundary values. -/
theorem NormalTraces.cancel (hn : NormalTraces mesh Y) (hc : ∀ i, Continuous (Y i))
    (hφ : Continuous φ) :
    (∑ i, ∑ j, edgeFlux (mesh.elem i) (fun x => φ x • Y i x) j)=0 := by
  rw [← Fintype.sum_prod_type']
  refine sum_incident mesh (fun d => edgeFlux (mesh.elem d.1)
    (fun x => φ x • Y d.1 x) d.2) ?_
  intro o
  have hi (o' : Fin n × Fin 3) (_ : o' ∈ incident mesh o) :
      IntervalIntegrable (fun t => φ (param mesh o t)*observe mesh (Y o'.1) o o' t)
        volume 0 1 :=
    ((hφ.comp (param_continuous mesh o)).mul
      (observe_continuous mesh (hc _) o o')).intervalIntegrable _ _
  rw [Finset.sum_congr rfl (fun _ he => normal_integral he φ Y),
    ← intervalIntegral.integral_finset_sum hi]
  apply intervalIntegral.integral_zero_ae
  filter_upwards with t ht
  rw [uIoc_of_le zero_le_one] at ht
  simp only [← Finset.mul_sum,hn.sum o (Ioc_subset_Icc_self ht),mul_zero]

end Conforming

end CNSAV.Domain
