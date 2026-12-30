import CNSAV.WeakParts

/-! Finite assembly of weak gradients and reduction to scalar tests. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Include a real coefficient in component i of Euclidean space. -/
noncomputable def inject (i : ι) : ℝ →L[ℝ] EuclideanSpace ℝ ι :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)

/-- Include a square-integrable scalar in a single component. -/
noncomputable def insertField (Ω : Polygon) (i : ι) :
    Scalar Ω →ₗ[ℝ] Mass Ω (EuclideanSpace ℝ ι) :=
  (inject i).compLpₗ 2 (area Ω)

/-- Coordinate identity for the inclusion. -/
theorem coord_insert (q : Scalar Ω) (i j : ι) :
    coord Ω i (insertField Ω j q)=if i=j then q else 0 := by
  apply Lp.ext
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp (insertField Ω j q),
    (inject j).coeFn_compLp q,Lp.coeFn_zero (μ := area Ω) (E := ℝ) (p := 2)] with x hx hy hz
  change insertField Ω j q x=inject j (q x) at hy
  rw [hy] at hx
  change coord Ω i (insertField Ω j q) x=inject j (q x) i at hx
  rw [hx]
  by_cases h : i=j
  · simp [inject,h]
  · rw [if_neg h,hz]
    simp [inject,EuclideanSpace.single_apply,h]

/-- Assemble a Euclidean mass field from finitely many scalar components. -/
noncomputable def assemble (a : ι → Scalar Ω) : Mass Ω (EuclideanSpace ℝ ι) :=
  ∑ j, insertField Ω j (a j)

/-- Recover each of the supplied components. -/
theorem coord_assemble (a : ι → Scalar Ω) (i : ι) :
    coord Ω i (assemble a)=a i := by
  simp [assemble,map_sum,coord_insert]

/-- Every row of a weak gradient is the weak gradient of the
corresponding scalar component, with the same boundary convention. -/
theorem Grad.component (h : Grad b u g) (i : Fin 2) :
    ScalarGrad b (coord Ω i u) (assemble (fun j : Fin 2 => coord Ω (i,j) g)) := by
  intro j
  rw [coord_assemble]
  exact h i j

/-- A single-component embedding preserves the trace condition. -/
theorem ScalarGrad.insert (h : ScalarGrad b q u) (i : Fin 2) :
    Grad b (insertField Ω i q) (assemble (fun p : Fin 2 × Fin 2 =>
      if p.1=i then coord Ω p.2 u else 0)) := by
  intro k j
  rw [coord_insert,coord_assemble]
  by_cases he : k=i
  · simpa only [he,if_true] using h j
  · simp only [if_neg he]
    exact (scalarGraph Ω b j).zero

/-- For a zero-trace scalar the zero extension has the same
interior gradient as its scalar Sobolev representative. -/
theorem scalar_trace (hq : q ∈ scalarFirst Ω true) : ScalarGrad true q (gradQ Ω q) := by
  obtain ⟨z,hz⟩ := hq
  have h : ScalarGrad false q z := fun j => (hz j).interior
  rw [gradQ,(scalarGradient Ω false).eval h]
  exact hz

end CNSAV.Domain
