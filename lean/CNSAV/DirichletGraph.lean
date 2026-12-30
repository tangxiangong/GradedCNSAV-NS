import CNSAV.GradientImage
import CNSAV.DirichletShift

/-! Variational scalar Dirichlet solvability and the full velocity test space on the given polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
variable {p q : Scalar Ω} {G : MatrixField Ω}
namespace Stationary

/-- The scalar weak Dirichlet graph is closed under separate mass
and gradient convergence. -/
theorem scalar_closed (v : ℕ → Scalar Ω) (y : Scalar Ω) (g : Velocity Ω)
    (hv : ∀ n, v n ∈ scalarFirst Ω true) (hy : Tendsto v atTop (𝓝 y))
    (hg : Tendsto (fun n => gradQ Ω (v n)) atTop (𝓝 g)) :
    y ∈ scalarFirst Ω true ∧ gradQ Ω y=g := by
  have h := ScalarGrad.limit (fun n => scalar_trace (hv n)) hy hg
  exact ⟨⟨_,h⟩,(scalarGradient Ω false).eval (fun j => (h j).interior)⟩

/-- The zero-trace scalar Poisson problem has a unique weak solution
for every mass load, before invoking any second derivative theorem. -/
theorem poisson (Ω : Polygon) :
    ∃ K : Scalar Ω →L[ℝ] Scalar Ω, ∀ q, K q ∈ scalarFirst Ω true ∧
      (∀ z ∈ scalarFirst Ω true, ⟪gradQ Ω (K q),gradQ Ω z⟫=⟪q,z⟫) ∧
      ∀ v ∈ scalarFirst Ω true,
        (∀ z ∈ scalarFirst Ω true, ⟪gradQ Ω v,gradQ Ω z⟫=⟪q,z⟫) → v=K q := by
  obtain ⟨J,hj,he⟩ := inverse (G := gradQ Ω) (X := scalarFirst Ω true)
    (C := 1+diam Ω.region) (fun _ hx => scalar_poincare hx)
  obtain ⟨K,hk⟩ := operator hj he (closed hj scalar_closed)
  refine ⟨K,fun q => ⟨(hk q).1,(hk q).2,?_⟩⟩
  intro v hv hv'
  let p := K q
  obtain ⟨hp,h⟩ := hk q
  have hd := (scalarFirst Ω true).sub_mem hv hp
  have hz : ⟪gradQ Ω (v-p),gradQ Ω (v-p)⟫=0 := by
    nth_rw 1 [map_sub]
    rw [inner_sub_left,hv' _ hd,h _ hd,sub_self]
  have hk := scalar_poincare hd
  rw [inner_self_eq_zero.mp hz,norm_zero,mul_zero] at hk
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hk)

/-- Closure of the vector Dirichlet graph uses all four distributional
components, with the test functions allowed across the boundary. -/
theorem vector_closed (v : ℕ → Velocity Ω) (y : Velocity Ω) (g : MatrixField Ω)
    (hv : ∀ n, v n ∈ dir Ω) (hy : Tendsto v atTop (𝓝 y))
    (hg : Tendsto (fun n => grad Ω (v n)) atTop (𝓝 g)) :
    y ∈ dir Ω ∧ grad Ω y=g := by
  have h : Grad true y g :=
    fun i j => Diff.limit (fun n => grad_zero_extension (hv n) i j)
      (coord_limit i hy) (coord_limit (i,j) hg)
  exact ⟨⟨_,h⟩,(vectorGradient Ω false).eval h.interior⟩

/-- The full test space before imposing incompressibility. -/
noncomputable def tests (Ω : Polygon) := gradients (dir Ω) (grad Ω)

/-- Each gradient specifies a unique no-slip velocity. -/
theorem velocities (Ω : Polygon) :
    ∃ J : tests Ω →L[ℝ] Velocity Ω, (∀ v, J v ∈ dir Ω ∧ grad Ω (J v)=v) ∧
      ∀ u ∈ dir Ω, ∃ v, J v=u := inverse (velocity_poincare Ω)

/-- The space of all no-slip tests is complete in the Dirichlet norm. -/
instance (Ω : Polygon) : CompleteSpace (tests Ω) := by
  obtain ⟨J,hj,_⟩ := velocities Ω
  exact (closed hj vector_closed).completeSpace_coe

end Stationary

end CNSAV.Domain
