import CNSAV.PolynomialForms
import CNSAV.SolenoidalAffine
import CNSAV.LoadQuadrature

/-! Polynomial representatives for pointwise evaluation of the weak forms on each physical element. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {U : Set Plane} {f g : Plane → Plane} {u v : Velocity Ω}
variable {A H : ℝ} {mesh : Triangulation Ω n H A}
    {p : Fin n → Plane → Plane} {e : Element}
variable {l : Level Ω A e} {w : Velocity Ω} {P : Scalar Ω} {b : Plane → Plane}
variable {F G B : Fin l.count → Plane → Plane} {R : Fin l.count → Plane → ℝ}

/-- Polynomial data of the given degree agree almost everywhere with
the mass class on each triangle. Their nodal values are pointwise. -/
def Values {ι : Type*} [Fintype ι] (mesh : Triangulation Ω n H A)
    (v : Mass Ω (EuclideanSpace ℝ ι)) (k : ℕ) (f : Fin n → Plane → EuclideanSpace ℝ ι) :=
  ∀ i, PolyField k (f i) ∧
    rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] f i

/-- Representatives of the velocity trial function with the degree
of its own element, independent of any boundary node convention. -/
theorem velocity_values (hu : u ∈ l.space.pair.vel) :
    ∃ F, Values l.triangulation u (velocityOrder e) F := by
  have h : VelocityShape l.triangulation e (rep u) := ((l.shapes.velocity _).mp hu).2
  exact Classical.skolem.mp (Cellwise.represent (velocity_order h))

/-- The pressure is an affine function on each element. -/
theorem pressure_values (hp : P ∈ l.space.pair.pres) :
    ∃ R : Fin l.count → Plane → ℝ, ∀ i, FEM.Polynomial 1 (R i) ∧
      rep P =ᵐ[volume.restrict (interior (l.triangulation.elem i).cell)] R i :=
  Classical.skolem.mp ((l.shapes.pressure _).mp hp).2

/-- Pointwise affine polynomials of a projected flux. -/
theorem flux_values (l : Level Ω A e) (w : Velocity Ω) :
    ∃ B, Values l.triangulation (l.flux w) 1 B :=
  Classical.skolem.mp (Cellwise.represent (rt_affine (helm_fixed.mp
    (l.rt.solenoidal w)) (mesh := l.triangulation) (l.rt.localShape w)))

/-- The gradient is represented by the Jacobian of the chosen
velocity polynomial, with no additional choice of representative. -/
theorem Values.gradient (hf : Values mesh u k p) (hu : u ∈ first Ω) :
    Values mesh (grad Ω u) k (fun i => jacobian (p i)) :=
  fun i => ⟨jacobian_degree (hf i).1,gradient_cell hu (hf i).1 (mesh.inside i) (hf i).2⟩

/-- Multiplication by the gradient is realized by the same
polynomials at every evaluation point. -/
theorem Values.transport (hf : Values l.triangulation u k F)
    (hb : Values l.triangulation (l.flux w) 1 B) (hu : u ∈ first Ω) :
    Values l.triangulation (advect Ω (l.flux w) u) (1+k)
      (fun i z => multiply (B i z) (jacobian (F i) z)) := by
  intro i
  refine ⟨advective_degree (hb i).1 (hf i).1,?_⟩
  filter_upwards [ae_restrict_of_ae (advect_rep (u := l.flux w) (l.scheme.flux.bounded w) u),
    (hb i).2,(hf.gradient hu i).2] with z ha ht hg
  exact ha.trans (congrArg₂ multiply ht hg)

/-- Exact assembly from any such vector or tensor representatives. -/
theorem Values.integral {ι : Type*} [Fintype ι] {u v : Mass Ω (EuclideanSpace ℝ ι)}
    {f g : Fin n → Plane → EuclideanSpace ℝ ι} {d : ℕ}
    (hf : Values mesh u k f) (hg : Values mesh v j g)
    (q : ∀ i, Quadrature (mesh.elem i) d) (h : k+j ≤ d) :
    (∑ i, (q i).apply (fun z => ⟪f i z,g i z⟫))=⟪u,v⟫ :=
  assemble_inner q (fun i => (hf i).2) (fun i => (hg i).2)
    (fun i => ((dot_degree (hf i).1 (hg i).1).mono h).openPoly _)

end CNSAV.Experiment
