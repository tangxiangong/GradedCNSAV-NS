import CNSAV.PairMoment
import CNSAV.EdgeMass

/-! The weighted pair of constant pressure gradients on adjacent cells detects the common tangential derivative of the pressure. -/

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
variable {G : Fin n → Plane} {p₁ p₂ : Plane} {R P : ℝ}

/-- Moment of both cell gradients against one quadratic edge shape. -/
noncomputable def momentVector (T U : Triangle) (g b x y : Plane) :=
  moment T x y • g+moment U x y • b

/-- The endpoint pressure difference is independent of the incidence.
The edge vector need not be normalized. -/
theorem Ends.increment (p : Ends T x y) (hp : Along T F g) :
    F x-F y=⟪g,x-y⟫ := by
  obtain ⟨_,⟨u,rfl⟩,v,rfl⟩ := p
  exact hp _ (node_mem _ _) _ (node_mem _ _)

/-- A bound on the moment vector gives a tangential difference bound
at scale h, with the same minimum moment on every pair of neighbors. -/
theorem edge_increment (p : Ends T x y) (q : Ends U x y)
    (hp : Along T F g) (hq : Along U F b)
    (hs : T.Shape h A) (hr : U.Shape h A) (hd : diam T.cell ≤ h)
    (he : ‖momentVector T U g b x y‖ ≤ R) :
    ‖⟪g,x-y⟫‖ ≤ R/(minMoment A*h) := by
  have ha := minMoment_pos hs.one
  have hh := hs.pos
  have hu := p.moment_pos hs
  have hv := q.moment_pos hr
  have hi : ⟪momentVector T U g b x y,x-y⟫=
      (moment T x y+moment U x y)*⟪g,x-y⟫ := by
    rw [momentVector,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      ← p.increment hp,← q.increment hq,add_mul]
  have hl : ‖x-y‖ ≤ h := by
    obtain ⟨_,⟨i,rfl⟩,j,rfl⟩ := p
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem T.compact.isBounded (node_mem _ _) (node_mem _ _)).trans hd
  have hb := (norm_inner_le_norm (𝕜 := ℝ) (momentVector T U g b x y) (x-y)).trans
    (mul_le_mul he hl (norm_nonneg _) ((norm_nonneg _).trans he))
  rw [hi,norm_mul,Real.norm_of_nonneg (add_pos hu hv).le] at hb
  have h₁ := (p.moment_lower hs).trans (le_add_of_nonneg_right hv.le)
  rw [le_div_iff₀ (mul_pos ha hh)]
  apply le_of_mul_le_mul_right _ hh
  exact (le_of_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)).trans hb)

/-- A bound on one cell gradient and on the common moment vector
controls its neighbor, including a cell with only one interior face. -/
theorem across_edge (p : Ends T x y) (q : Ends U x y)
    (hs : T.Shape h A) (hr : U.Shape h A) (hd : diam T.cell ≤ h)
    (he : ‖momentVector T U g b x y‖ ≤ R) (hg : h^2*‖g‖ ≤ M) :
    h^2*‖b‖ ≤ (R+AffinePressure.disk*M)/minMoment A := by
  have hv := q.moment_pos hr
  have hu := p.moment_pos hs
  have heq : moment U x y • b=momentVector T U g b x y-moment T x y • g := by
    rw [momentVector,add_sub_cancel_left]
  have hf := norm_sub_le (momentVector T U g b x y) (moment T x y • g)
  rw [← heq,norm_smul,norm_smul,Real.norm_of_nonneg hu.le,Real.norm_of_nonneg hv.le] at hf
  rw [le_div_iff₀ (minMoment_pos hs.one),mul_comm _ (minMoment A),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (q.moment_lower hr) (norm_nonneg _)).trans
    (hf.trans (add_le_add he ?_))
  apply (mul_le_mul_of_nonneg_right (p.moment_upper hd hs.pos) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hg disk_positive.le

end Mixed

end CNSAV.Domain
