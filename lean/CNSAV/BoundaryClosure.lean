import CNSAV.DirichletGraph
import CNSAV.InteriorDensity

/-! Dirichlet graph closures for the velocity and scalar weak problems on the physical polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}

/-- The classical zero-boundary scalar space on a polygon, defined
by approximation by compact smooth functions in the full H¹ norm. -/
def ScalarNoSlip (q : Scalar Ω) : Prop :=
  ∃ a : ℕ → Scalar Ω, (∀ n, a n ∈ core Ω ℝ) ∧
    Tendsto a atTop (𝓝 q) ∧ Tendsto (fun n => gradQ Ω (a n)) atTop (𝓝 (gradQ Ω q))

/-- The vector Dirichlet condition with the actual mass and
gradient norms, defined by the same compact core. -/
def NoSlip (u : Velocity Ω) : Prop :=
  ∃ a : ℕ → Velocity Ω, (∀ n, a n ∈ core Ω Plane) ∧
    Tendsto a atTop (𝓝 u) ∧ Tendsto (fun n => grad Ω (a n)) atTop (𝓝 (grad Ω u))

/-- On every polygon under consideration, extension by zero gives
the standard closure definition of H¹₀ for velocities. -/
theorem no_slip_iff : NoSlip u ↔ u ∈ dir Ω := by
  constructor
  · rintro ⟨a,ha,h,hg⟩
    exact (Stationary.vector_closed a _ _ (fun n => (core_strong _ (ha n)).1) h hg).1
  exact trace_density Ω u

/-- The row map of the full mass gradient is continuous for strong
limits of no-slip fields. The estimate requires no second derivatives. -/
theorem row_limit {a : ℕ → Velocity Ω} (ha : ∀ n, a n ∈ dir Ω) (hu : u ∈ dir Ω)
    (h : Tendsto (fun n => grad Ω (a n)) atTop (𝓝 (grad Ω u))) (i : Fin 2) :
    Tendsto (fun n => gradQ Ω (coord Ω i (a n))) atTop (𝓝 (gradQ Ω (coord Ω i u))) := by
  have he (v) (hv : v ∈ dir Ω) :
      gradQ Ω (coord Ω i v)=assemble (fun j : Fin 2 => coord Ω (i,j) (grad Ω v)) :=
    (scalarGradient Ω false).eval (fun j => ((grad_zero_extension hv).component i j).interior)
  rw [he u hu]
  simp_rw [fun n => he (a n) (ha n)]
  unfold assemble
  exact tendsto_finset_sum _ (fun j _ =>
    (((inject j).compLpL 2 (area Ω)).continuous.tendsto _).comp (coord_limit (i,j) h))

/-- Equivalence of the weak zero extension and H¹ closure of the
compact core for scalar data. This checks the trace on Poisson tests. -/
theorem scalar_no_slip_iff : ScalarNoSlip q ↔ q ∈ scalarFirst Ω true := by
  constructor
  · rintro ⟨a,ha,h,hg⟩
    refine (Stationary.scalar_closed a _ _ (fun n => ?_) h hg).1
    obtain ⟨φ,hφ,he⟩ := core_rep (ha n)
    rw [he]
    exact ⟨_,hφ.scalar_grad true⟩
  intro hq
  let j : Fin 2 := 0
  have hd : insertField Ω j q ∈ dir Ω := ⟨_,(scalar_trace hq).insert j⟩
  obtain ⟨a,ha,hm,hg⟩ := no_slip_iff.mpr hd
  have hc := coord_limit j hm
  have ht := row_limit (fun n => (core_strong _ (ha n)).1) hd hg j
  rw [coord_insert,if_pos rfl] at hc ht
  refine ⟨_,fun n => ?_,hc,ht⟩
  obtain ⟨f,hf,he⟩ := core_rep (ha n)
  rw [he,hf.component]
  exact (hf.linear (EuclideanSpace.proj j)).member

end CNSAV.Domain
