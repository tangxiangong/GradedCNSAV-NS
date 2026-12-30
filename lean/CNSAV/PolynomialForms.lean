import CNSAV.PhysicalLevel
import CNSAV.OpenPolynomial
import CNSAV.CellDivergence

/-! Element polynomial degrees of the exact mass, stiffness, pressure and advection integrands. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {U : Set Plane} {f g : Plane → Plane} {u v : Velocity Ω}
variable {A H : ℝ} {mesh : Triangulation Ω n H A}
    {p : Fin n → Plane → Plane} {e : Element}
variable {l : Level Ω A e} {w : Velocity Ω} {P : Scalar Ω} {b : Plane → Plane}

/-- The two velocity degrees, retaining the actual MINI enrichment. -/
def velocityOrder : Element → ℕ
  | .taylorHood => 2
  | .mini => 3

/-- Real-arithmetic quadrature orders used for the two discrete schemes. -/
def formOrder : Element → ℕ
  | .taylorHood => 6
  | .mini => 8

/-- Every conforming trial velocity has the indicated degree. -/
theorem velocity_order (hv : VelocityShape mesh e f) :
    PiecePoly mesh (velocityOrder e) f := by
  cases e with
  | taylorHood => exact hv
  | mini => exact hv.cubic

/-- The components of the full classical Jacobian of a representative
are polynomials, including the two diagonal components. -/
theorem jacobian_degree (hf : PolyField k f) : PolyField k (jacobian f) := by
  rintro ⟨i,j⟩
  simp only [jacobian_apply,← component_derivative hf.smooth]
  exact (hf i).derivative _

/-- Degree bound for any Euclidean or Frobenius product. -/
theorem dot_degree {ι : Type*} [Fintype ι] {F G : Plane → EuclideanSpace ℝ ι}
    (hf : PolyField k F) (hg : PolyField j G) :
    FEM.Polynomial (k+j) (fun x => ⟪F x,G x⟫) := by
  classical
  have h (S : Finset ι) : FEM.Polynomial (k+j)
      (fun x => ∑ i ∈ S, F x i*G x i) := by
    induction S using Finset.induction_on with
    | empty => simpa using (FEM.Polynomial.constant 0).mono (Nat.zero_le (k+j))
    | @insert i S hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((hf i).mul (hg i)).add ih
  simpa [PiLp.inner_apply,mul_comm] using h Finset.univ

/-- The advective derivative uses an affine solenoidal RT field. -/
theorem advective_degree (hb : PolyField 1 b) (hf : PolyField k f) :
    PolyField (1+k) (fun z => multiply (b z) (jacobian f z)) :=
  fun i => ((hb 0).mul (jacobian_degree hf (i,0))).add ((hb 1).mul (jacobian_degree hf (i,1)))

/-- Classical gradient represents the weak gradient on every open cell
where velocity and polynomial agree almost everywhere. -/
theorem gradient_cell (hu : u ∈ first Ω) (hf : PolyField k f) (hi : interior T.cell ⊆ Ω.region)
    (he : rep u =ᵐ[volume.restrict (interior T.cell)] f) :
    rep (grad Ω u) =ᵐ[volume.restrict (interior T.cell)] jacobian f := by
  have h (i j : Fin 2) := (grad_partial hu i j).local_eq (coord_integrable _ _)
    isOpen_interior hi (hf i).smooth
      (he.mono fun _ hx => congrArg (fun z => z i) hx)
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with z hz
  ext ⟨i,j⟩
  exact (hz i j).trans (component_derivative hf.smooth i z _)

/-- Scalar divergence pairing on the actual element. -/
theorem divergence_cell (he : rep (grad Ω u) =ᵐ[volume.restrict (interior T.cell)] jacobian f) :
    rep (divergence Ω u) =ᵐ[volume.restrict (interior T.cell)] divPoint f := by
  rw [divergence,LinearMap.comp_apply,trace,LinearMap.add_apply]
  filter_upwards [ae_restrict_of_ae (rep_add (coord Ω (0,0) (grad Ω u))
    (coord Ω (1,1) (grad Ω u))),ae_restrict_of_ae (coord_rep (grad Ω u) (0,0)),
    ae_restrict_of_ae (coord_rep (grad Ω u) (1,1)),he] with z ha h₁ h₂ hz
  rw [ha,Pi.add_apply,h₁,h₂,hz]
  rfl

end CNSAV.Experiment
