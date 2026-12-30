import CNSAV.MixedGluing
import CNSAV.BubbleAverage
import CNSAV.BubbleDominance

/-! Construction of the MINI pressure test with independent interior bubbles and pointwise estimates uniform over the mesh. -/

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

/-- Local MINI test for a constant pressure gradient, with the same
diameter scaling as the tangential Taylor–Hood field. -/
noncomputable def miniTest (T : Triangle) (h : ℝ) (g x : Plane) : Plane :=
  T.bubble x • (h^2 • g)

/-- Assemble the MINI bubbles using only the open elements. -/
noncomputable def bubbles (mesh : Triangulation Ω n h A) (G : Fin n → Plane) (x : Plane) :=
  ∑ i, (interior (mesh.elem i).cell).indicator (miniTest (mesh.elem i) h (G i)) x

/-- The representative agrees everywhere on each closed element, with
zero values on the entire mesh skeleton. -/
theorem bubbles_cell (mesh : Triangulation Ω n h A) (G : Fin n → Plane) (i : Fin n) :
    EqOn (bubbles mesh G) (miniTest (mesh.elem i) h (G i)) (mesh.elem i).cell := by
  intro x hx
  rw [bubbles,Finset.sum_eq_single i]
  · by_cases hm : x ∈ interior (mesh.elem i).cell
    · exact indicator_of_mem hm _
    rw [indicator_of_notMem hm,miniTest,bubble_zero hx hm,zero_smul]
  · exact fun j _ hj => indicator_of_notMem (exclude hj.symm hx) _
  · simp

/-- The piecewise bubbles vanish outside the open polygon. -/
theorem bubbles_zero (mesh : Triangulation Ω n h A) (G : Fin n → Plane)
    (hx : x ∉ Ω.region) : bubbles mesh G x=0 := by
  apply Finset.sum_eq_zero
  exact fun i _ => indicator_of_notMem (fun he => hx (mesh.inside i he)) _

/-- The mass norm scaling of the local MINI field. -/
theorem mini_le (h : ℝ) (g : Plane) (hx : x ∈ T.cell) :
    ‖miniTest T h g x‖ ≤ h^2*‖g‖ := by
  obtain ⟨hl,hu⟩ := bubble_interval hx
  rw [miniTest,norm_smul,norm_smul,Real.norm_of_nonneg hl,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (by positivity) hu

/-- The pairing is exactly the cubic product times the pressure energy,
so the same uniform lower bound as for Taylor–Hood applies. -/
theorem mini_coercive (hs : T.Shape h A) (hx : x ∈ T.cell) (g : Plane) :
    T.bubble x*(h^2*‖g‖^2) ≤ (4*A)^2*⟪g,miniTest T h g x⟫ := by
  rw [miniTest,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hb := (bubble_interval hx).1
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith only [hs.one]))

/-- An actual no-slip MINI velocity with the specified gradient
coefficients on all elements. -/
theorem mini_velocity (mesh : Triangulation Ω n h A) (G : Fin n → Plane) :
    ∃ w ∈ dir Ω, VelocityShape mesh .mini (rep w) ∧ ∀ i,
      rep w =ᵐ[volume.restrict (interior (mesh.elem i).cell)] miniTest (mesh.elem i) h (G i) := by
  obtain ⟨w,hw,he⟩ := glued_velocity mesh (fun i =>
    (mesh.elem i).bubble_poly.smooth.smul (contDiff_const (c := h^2 • G i)))
      (bubbles_cell mesh G) (fun _ hx => bubbles_zero mesh G hx)
  refine ⟨w,hw,?_,he⟩
  intro i j
  refine ⟨fun _ => 0,h^2*G i j,(FEM.Polynomial.constant 0).mono (by decide),?_⟩
  filter_upwards [he i] with z hz
  simp only [hz,PiLp.smul_apply,smul_eq_mul,zero_add]
  ring

end Mixed

end CNSAV.Domain
