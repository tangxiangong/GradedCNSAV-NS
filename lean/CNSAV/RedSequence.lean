import CNSAV.RedRefinement

/-! Existence of a genuine refining sequence on every polygon, with fixed quasi-uniformity and an interior vertex on each triangle. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
open Fan
namespace Red

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}
variable {h A : ℝ} {n : ℕ} {m : Triangulation Ω n h A}
    {k l : Option (Fin 3)} {f : Plane → ℝ} {a₀ b₀ : Option Plane}

/-- Iterate the red refinement, never increasing the original shape constant. -/
theorem iterate (m : Triangulation Ω n h A) (hv : ∀ i, InteriorVertex Ω (m.elem i)) (j : ℕ) :
    ∃ (N : ℕ) (p : Triangulation Ω N (h*(1/2)^j) A), ∀ i, InteriorVertex Ω (p.elem i) := by
  induction j with
  | zero =>
    rw [pow_zero,mul_one]
    exact ⟨n,m,hv⟩
  | succ j ih =>
    obtain ⟨_,p,hp⟩ := ih
    rw [pow_succ,← mul_assoc,mul_one_div]
    exact Red.refine p hp

/-- No mesh-existence premise is needed for the geometric part of the
counterexample. Every bounded open convex polygon has conforming refinements
with actual maximal diameters decreasing to zero. -/
theorem refining (Ω : Polygon) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ (count : ℕ → ℕ) (size : ℕ → ℝ)
      (p : ∀ i, Triangulation Ω (count i) (size i) A),
      Tendsto size atTop (𝓝 0) ∧ ∀ i j, InteriorVertex Ω ((p i).elem j) := by
  obtain ⟨n,h,A,m,ha,hv⟩ := initial Ω
  choose N p hp using iterate m hv
  refine ⟨A,ha,N,fun j => h*(1/2)^j,p,?_,hp⟩
  simpa using (tendsto_const_nhds (x := h) (f := atTop)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num))

end Red

end CNSAV.FEM
