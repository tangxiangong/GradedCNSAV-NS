import CNSAV.PatchInfSup

/-! The cell count needed for the Taylor–Hood test follows on all sufficiently fine triangulations of the original domain. -/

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

/-- The polygon area is at most n times the area upper bound of
one element. The skeleton has zero area. -/
theorem area_count (mesh : Triangulation Ω n h A) :
    volume.real Ω.region ≤ (n:ℝ)*(AffinePressure.disk*h^2) := by
  have hi : IntegrableOn (fun _ : Plane => (1:ℝ)) Ω.region :=
    integrableOn_const Ω.bounded.measure_lt_top.ne
  have he : (∫ _z in Ω.region, (1:ℝ))=volume.real Ω.region := by
    simp [smul_eq_mul]
  rw [← he,setIntegral_congr_set (open_cells mesh).symm,
    integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet) mesh.disjoint
      (fun i => hi.mono_set (mesh.inside i))]
  apply le_trans (b := ∑ _i : Fin n, AffinePressure.disk*h^2)
  · apply Finset.sum_le_sum
    intro i _
    simpa [setIntegral_const,smul_eq_mul] using area_upper (mesh.diameter i) mesh.pos
  simp

/-- A fixed positive spatial threshold depending only on the
area of the physical polygon. The statement is simultaneous in
the affine bound and does not involve a time step. -/
theorem minimum_cells (Ω : Polygon) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (n : ℕ) (h A : ℝ), Triangulation Ω n h A → h < ρ → 3 ≤ n := by
  have ha : 0 < volume.real Ω.region :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume Ω.nonempty).ne' Ω.bounded.measure_lt_top.ne
  have hf : Continuous (fun h : ℝ => 2*(AffinePressure.disk*h^2)) := by fun_prop
  have he : ∀ᶠ h : ℝ in 𝓝 0, 2*(AffinePressure.disk*h^2) < volume.real Ω.region :=
    hf.continuousAt.eventually (gt_mem_nhds (by simpa using ha))
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ρ,hρ,?_⟩
  intro n h A mesh hh
  have hi : h ∈ ball (0:ℝ) ρ := by simpa [mem_ball,Real.dist_eq,abs_of_pos mesh.pos] using hh
  by_contra! hn
  have hc : (n:ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
  have hd := disk_positive
  exact (not_lt_of_ge ((area_count mesh).trans
    (mul_le_mul_of_nonneg_right hc (by positivity)))) (hb hi)

/-- Automatic uniform mixed stability on every sufficiently fine
mesh, or immediately for MINI and Taylor–Hood meshes with three or
more cells. Both constants precede any choice of triangulation. -/
theorem fine_meshes (Ω : Polygon) (ha : 1 ≤ A) :
    ∃ β ρ : ℝ, 0 < β ∧ 0 < ρ ∧
      ∀ (e : Element) (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h A),
        (e=.mini ∨ 3 ≤ n ∨ h < ρ) → InfSup mesh e β := by
  obtain ⟨β,hb,a⟩ := all_meshes Ω ha
  obtain ⟨ρ,hr,b⟩ := minimum_cells Ω
  refine ⟨β,ρ,hb,hr,?_⟩
  intro e n h mesh he
  apply a e n h mesh
  rintro rfl
  rcases he with h|h|h
  · cases h
  · exact h
  exact b _ _ _ mesh h

end Mixed

end CNSAV.Domain
