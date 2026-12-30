import CNSAV.PressureMean

/-! Integration by parts with one no-slip field. The single
classical density input concerns the full H¹₀ space, with no
solenoidal or finite element constraint. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}

/-- Density of compact smooth fields in the zero-extension H¹
space of a Lipschitz domain (McLean, 2000, Chapter 3). -/
def TraceDensity (Ω : Polygon) :=
  ∀ v ∈ dir Ω, ∃ a : ℕ → Velocity Ω, (∀ n, a n ∈ core Ω Plane) ∧
    Tendsto a atTop (𝓝 v) ∧ Tendsto (fun n => grad Ω (a n)) atTop (𝓝 (grad Ω v))

/-- The projected component is the corresponding smooth scalar
representative of a smooth field. -/
theorem Test.component (hf : Test Ω f) (i : Fin 2) :
    Domain.coord Ω i hf.mass=(hf.linear (EuclideanSpace.proj i)).mass :=
  rep_ext (ae_restrict_of_ae ((hf.coord i).trans
    (hf.linear (EuclideanSpace.proj i)).representative.symm))

/-- Directional derivative of a component in the smooth case. -/
theorem Test.entry (hf : Test Ω f) (i j : Fin 2) :
    Domain.coord Ω (i,j) (Domain.grad Ω hf.mass)=
      ((hf.linear (EuclideanSpace.proj i)).along (axis j)).mass := by
  have h := grad_spec (dir_first _ hf.dir) i j
  rw [hf.component] at h
  have hg := (hf.linear (EuclideanSpace.proj i)).scalar_grad false j
  rw [← (hf.linear (EuclideanSpace.proj i)).gradQ,
    (hf.linear (EuclideanSpace.proj i)).direction] at hg
  exact h.unique hg

/-- Coordinate integration by parts for one smooth vector test. -/
theorem Diff.entry {p : Scalar Ω} (h : Diff false j p q) (hu : u ∈ core Ω Plane) (i : Fin 2) :
    ⟪coord Ω i u,q⟫= -⟪coord Ω (i,j) (grad Ω u),p⟫ := by
  obtain ⟨_,hf,rfl⟩ := core_rep hu
  rw [hf.component,hf.entry]
  exact h.parts _

/-- Taking an L² component preserves mass convergence. -/
theorem coord_limit {ι : Type*} [Fintype ι] (i : ι)
    {a : ℕ → Mass Ω (EuclideanSpace ℝ ι)} {v : Mass Ω (EuclideanSpace ℝ ι)}
    (h : Tendsto a atTop (𝓝 v)) :
    Tendsto (fun n => coord Ω i (a n)) atTop (𝓝 (coord Ω i v)) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 (area Ω)).continuous.tendsto v).comp h

/-- Integration by parts against an arbitrary no-slip velocity.
The differentiated coefficients themselves need no boundary condition. -/
theorem Diff.weak {p : Scalar Ω} (h : Diff false j p q)
    (hd : TraceDensity Ω) (hu : u ∈ dir Ω) (i : Fin 2) :
    ⟪coord Ω i u,q⟫= -⟪coord Ω (i,j) (grad Ω u),p⟫ := by
  obtain ⟨a,ha,h₁,h₂⟩ := hd u hu
  have h₃ : Tendsto (fun n => ⟪coord Ω i (a n),q⟫) atTop (𝓝 ⟪coord Ω i u,q⟫) :=
    (coord_limit i h₁).inner tendsto_const_nhds
  have h₄ : Tendsto (fun n => ⟪coord Ω (i,j) (grad Ω (a n)),p⟫) atTop
      (𝓝 ⟪coord Ω (i,j) (grad Ω u),p⟫) :=
    (coord_limit (i,j) h₂).inner tendsto_const_nhds
  refine tendsto_nhds_unique h₃ (h₄.neg.congr ?_)
  exact fun n => (h.entry (ha n) i).symm

/-- Pressure against the divergence of a no-slip velocity. -/
theorem pressure_parts (hd : TraceDensity Ω) (hq : q ∈ scalarFirst Ω false)
    (hu : u ∈ dir Ω) : ⟪gradQ Ω q,u⟫= -⟪q,divergence Ω u⟫ := by
  have h : ScalarGrad false q (gradQ Ω q) := (scalarGradient Ω false).spec hq
  rw [real_inner_comm,component_pair,Fin.sum_univ_two,divergence,LinearMap.comp_apply,
    trace,LinearMap.add_apply,inner_add_right,real_inner_comm _ q,real_inner_comm _ q]
  rw [(h 0).weak hd hu 0,(h 1).weak hd hu 1,neg_add]

/-- The converse implication: no-slip and zero L² divergence give
the full mass constraint, including zero normal trace. -/
theorem dir_free (hd : TraceDensity Ω) (hu : u ∈ dir Ω) (hz : divergence Ω u=0) :
    u ∈ free Ω := by
  apply free_iff.mpr
  intro q hq
  rw [real_inner_comm,pressure_parts hd hq hu,hz,inner_zero_right,neg_zero]

end CNSAV.Domain
