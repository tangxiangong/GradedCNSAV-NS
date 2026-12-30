import CNSAV.Semigroup
import CNSAV.StrongStokes

/-! The homogeneous evolution solves the equation for the negative projected Laplacian. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A t : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}

/-- The homogeneous velocity lies on the physical Stokes graph at
every positive time. The adjoint identity is tested on the whole
operator domain without assuming an H¹ initial value. -/
theorem StokesRegularity.generator (reg : StokesRegularity Ω A) (hd : TraceDensity Ω)
    (sol : ∀ z, Stokes z (K z)) (p : Inverse K (helm Ω)) (a : Heat K (helm Ω))
    (ht : 0 < t) (x : Velocity Ω) :
    a.E t x ∈ stokesDomain Ω ∧ stokes Ω (a.E t x)=a.first t x := by
  have he := sol (-a.first t x)
  rw [map_neg,a.ode _ _ ht,neg_neg] at he
  have hx := helm_fixed.mp (a.first_projected p x ht)
  apply (reg.adjoint hd he.constraint hx).mp
  intro v hv
  rw [real_inner_comm,stokes_test hd hv he.boundary he.constraint,
    real_inner_comm,he.test _ hv.1.1 hv.2,inner_neg_left,neg_neg]

/-- The evolution has the strong derivative prescribed by the
continuous no-slip Stokes operator on any ambient initial load. -/
theorem StokesRegularity.evolution (reg : StokesRegularity Ω A) (hd : TraceDensity Ω)
    (sol : ∀ z, Stokes z (K z)) (p : Inverse K (helm Ω)) (a : Heat K (helm Ω))
    (ht : 0 < t) (x : Velocity Ω) :
    a.E t x ∈ stokesDomain Ω ∧
      HasDerivAt (fun s => a.E s x) (stokes Ω (a.E t x)) t := by
  obtain ⟨h,he⟩ := reg.generator hd sol p a ht x
  exact ⟨h,he.symm ▸ a.d₁ x _ ht⟩

end CNSAV.Domain
