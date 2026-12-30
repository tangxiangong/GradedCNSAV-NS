import CNSAV.UniformGeometry
import CNSAV.CellAssembly
import CNSAV.ActualFields

/-! Uniform essential-supremum inverse estimates for the actual discrete fields. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {ι : Type*} [Fintype ι] {z : Mass Ω (EuclideanSpace ℝ ι)}
    {hs : strong Ω ≤ bounded Ω}

/-- Transfer an almost-everywhere uniform bound to the finite
essential supremum, including the case of a zero upper bound. -/
theorem sup_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Mass Ω E} {B : ℝ} (hb : 0 ≤ B) (h : ∀ᵐ y ∂area Ω, ‖x y‖ ≤ B) :
    x ∈ finiteAt Ω E 0 ∧ normAt 0 x ≤ B := by
  refine ⟨MemLp.of_bound (Lp.aestronglyMeasurable x) B h,?_⟩
  rw [normAt,index_zero,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound h)).trans_eq (ENNReal.toReal_ofReal hb)

/-- The open element bounds combine to a bound at almost every
point, using the global mass only once. -/
theorem polynomial_sup (geom : Geometry mesh κ C) (ref : ReferenceBound ι 6 C)
    (hp : Cellwise mesh 6 (rep z)) :
    z ∈ finiteAt Ω (EuclideanSpace ℝ ι) 0 ∧ h*normAt 0 z ≤ A*‖z‖ := by
  have hh := mesh.pos
  have hk := zero_lt_one.trans_le geom.one
  have hc := zero_lt_one.trans_le ref.one
  have ha := (show 0 < 2*κ*C by positivity).trans_le geom.inverse
  have h₁ : ∀ᵐ x ∂area Ω, ‖z x‖ ≤ A*‖z‖/h := by
    apply cells_ae mesh
    intro i
    obtain ⟨p,hp,he⟩ := hp.represent i
    filter_upwards [he,cell_rep mesh z i,ae_restrict_mem isOpen_interior.measurableSet]
      with x hx hz hi
    rw [← hz,hx,le_div_iff₀ hh,mul_comm]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow]
    exact (ref.physical_value (geom.shape i) hp hi).trans
      (mul_le_mul (pow_le_pow_left₀ (by positivity) geom.inverse _)
        (cell_mass_le he.symm) (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  obtain ⟨hf,hs⟩ := sup_bound (by positivity) h₁
  exact ⟨hf,by rw [mul_comm]; exact (le_div_iff₀ hh).mp hs⟩

/-- A weak full gradient with polynomial values is a piecewise
polynomial tensor on exactly the same cells. -/
theorem polynomial_gradient (hv : v ∈ first Ω) (hp : PiecePoly mesh k (rep v)) :
    Cellwise mesh k (rep (grad Ω v)) := by
  rintro t ⟨i,j⟩
  exact (grad_partial hv i j).polynomial (coord_integrable _ _) (mesh.inside t) (hp t i)

/-- Both supremum inverse estimates in the RT and projected-test
arguments, with finite gradient membership for every exponent. -/
theorem polynomialBounds (geom : Geometry mesh κ C) (hs : strong Ω ≤ bounded Ω) :
    PolynomialBounds mesh (fields hs) (coords Ω) := by
  have h₁ (v : Velocity Ω) (hp : PiecePoly mesh 3 (rep v)) :=
    polynomial_sup (z := v) geom geom.reference.vector (hp.mono (by decide))
  have h₂ (v : Velocity Ω) (hv : v ∈ dir Ω) (hp : PiecePoly mesh 3 (rep v)) :=
    polynomial_sup (z := grad Ω v) geom geom.reference.tensor
      ((polynomial_gradient (dir_first Ω hv) hp).mono (by decide))
  exact ⟨fun v hp => (h₁ v hp).1,fun v hp => (h₁ v hp).2,
    fun v hv hp t _ => ⟨hv,finite_of_sup (h₂ v hv hp).1 t⟩,
    fun v hv hp => (h₂ v hv hp).2⟩

end CNSAV.Domain
