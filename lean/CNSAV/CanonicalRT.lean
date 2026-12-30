import CNSAV.RTDivergence
import CNSAV.TriangleGreen
import CNSAV.PhysicalStream
import CNSAV.UniformGeometry

/-! Local canonical Raviart–Thomas estimates and assembly on the physical mesh. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {p : Scalar Ω} {f : Plane → Plane} {φ : Plane → ℝ} {T : Triangle}
    {a : Fin n → Plane} {c : Fin n → ℝ}
    {Y : Fin n → Plane → Plane} {Q : (Fin n → Plane) → (Fin n → ℝ) → Scalar Ω}

/-- Squared mass of a physical field on one open triangle. -/
noncomputable def cellSquare (mesh : Triangulation Ω n h A) {E : Type*} [NormedAddCommGroup E]
    (u : Mass Ω E) (i : Fin n) := ∫ x in interior (mesh.elem i).cell, ‖rep u x‖^2

/-- Summation over the mesh recovers the physical squared norm exactly. -/
theorem sum_cellSquare (mesh : Triangulation Ω n h A) {E : Type*} [NormedAddCommGroup E]
    (u : Mass Ω E) : (∑ i, cellSquare mesh u i)=‖u‖^2 :=
  cell_masses (mesh := mesh) (v := u) (u := fun _ => rep u) (fun _ => .refl _ _)

/-- Classical RT₁ interpolation on affine simplices, in squared
local L² norms at orders one and two. The interpolant is H₀(div)
for zero boundary data. See Raviart–Thomas (1977), and
Boffi–Brezzi–Fortin (2013), Chapter 2. No condition on the divergence
of the input or the output is assumed beyond H(div) membership. -/
def CanonicalRT (mesh : Triangulation Ω n h A) :=
  ∀ u ∈ strong Ω, ∃ v p y z, NormalZero v p ∧ RTShape mesh (rep v) ∧
    CellTraces mesh (coords Ω) u y ∧ CellTraces mesh (coords Ω) v z ∧
    Moments mesh y z ∧
    (∀ i, cellSquare mesh (u-v) i ≤ (A*h)^2*cellSquare mesh (grad Ω u) i) ∧
    (∀ i, cellSquare mesh (u-v) i ≤ (A*h^2)^2*
      (cellSquare mesh (grad Ω (derivative Ω 0 u)) i+
       cellSquare mesh (grad Ω (derivative Ω 1 u)) i))

/-- Build both orders and the commuting diagram from element moments,
using the weak divergence of the actual H₀(div) interpolant. -/
theorem CanonicalRT.interpolation (a : CanonicalRT mesh) (hd : TraceDensity Ω)
    (hs : strong Ω ≤ bounded Ω) :
    RTInterpolation (forms hs) (pressure Ω) (operators Ω) (coords Ω) mesh := by
  intro u hu
  obtain ⟨v,p,y,z,m,shape,hy,hz,hMom,h₁,h₂⟩ := a _ hu
  obtain ⟨Q,hQ⟩ := discontinuous_tests mesh
  obtain ⟨a,c,rfl⟩ := rt_divergence m shape hQ
  obtain ⟨i,_⟩ := mesh.largest
  have ha := zero_lt_one.trans_le (mesh.shape i).one
  have hh := mesh.pos
  have hu' : u ∈ strong Ω := hu
  refine ⟨v,shape,⟨Q,a,c,y,z,hQ,hy,hz,hMom,(normal_dir hd hu'.1).cell_green triangle_green hQ hy,
    m.cell_green triangle_green hQ hz,fun w hw => m w hw.1⟩,?_,?_⟩
  · have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
    rw [← Finset.mul_sum,sum_cellSquare,sum_cellSquare,← mul_pow] at b
    change ‖u-v‖ ≤ A*h*‖grad Ω u‖
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp b
  · have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₂ i)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,sum_cellSquare,sum_cellSquare,sum_cellSquare] at b
    change ‖u-v‖ ≤ A*h^2*strongNorm u
    apply (sq_le_sq₀ (norm_nonneg _) (by unfold strongNorm firstNorm; positivity)).mp
    rw [mul_pow]
    refine b.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    unfold strongNorm firstNorm
    linarith only [sq_nonneg (‖u‖+‖grad Ω u‖),show 0 ≤
      (‖u‖+‖grad Ω u‖)*(‖grad Ω (derivative Ω 0 u)‖+‖grad Ω (derivative Ω 1 u)‖) by positivity,
      show 0 ≤ ‖grad Ω (derivative Ω 0 u)‖*‖grad Ω (derivative Ω 1 u)‖ by positivity]

end CNSAV.Domain
