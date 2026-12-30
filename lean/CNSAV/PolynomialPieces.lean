import CNSAV.SmoothPiece
import CNSAV.PolynomialGradient
import CNSAV.Broken

/-! Actual polynomial zero extensions in the broken difference estimate. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {ι : Type*} [Fintype ι] {z : Mass Ω (EuclideanSpace ℝ ι)}
    {hs : strong Ω ≤ bounded Ω}

/-- Assemble the pieces of a cellwise polynomial with values in
a Euclidean space. The energy estimate is local, before summation. -/
theorem fixed_pieces (shape : ∀ i, (mesh.elem i).Shape h κ) (ref : ReferenceBound ι k C)
    (hp : Cellwise mesh k (rep z)) :
    ∃ b : Pieces mesh (EuclideanSpace ℝ ι), FEM.assemble b.value =ᵐ[volume] rep z ∧
      b.mass=‖z‖^2 ∧ ∀ i, h^2*massSq (b.gradient i) ≤ (κ*C)^2*massSq (b.value i) := by
  choose p hp he using hp.represent
  let b : Pieces mesh (EuclideanSpace ℝ ι) :=
    ⟨fun i => (interior (mesh.elem i).cell).indicator (p i),
      fun i => (interior (mesh.elem i).cell).indicator (fderiv ℝ (p i)),
      fun i => smooth_piece _ (hp i).smooth⟩
  have he' := fun i => (he i).symm
  refine ⟨b,cut_assembly he',?_,?_⟩
  · change (∑ i, massSq ((interior (mesh.elem i).cell).indicator (p i)))=_
    simp_rw [cut_mass]
    exact cell_masses he'
  · intro i
    change h^2*massSq ((interior (mesh.elem i).cell).indicator (fderiv ℝ (p i))) ≤
      (κ*C)^2*massSq ((interior (mesh.elem i).cell).indicator (p i))
    rw [cut_mass,cut_mass]
    exact ref.physical_gradient (shape i) (hp i)

/-- The chosen geometry bound absorbs the constant for the
specified polynomial degree, giving the coefficient used for
the discrete Hessian and convective product. -/
theorem polynomial_pieces (geom : Geometry mesh κ C) (ref : ReferenceBound ι k C)
    (hp : Cellwise mesh k (rep z)) :
    ∃ b : Pieces mesh (EuclideanSpace ℝ ι), FEM.assemble b.value =ᵐ[volume] rep z ∧
      b.mass=‖z‖^2 ∧ ∀ i, h^2*massSq (b.gradient i) ≤ A^2*massSq (b.value i) := by
  obtain ⟨b,he,hm,hi⟩ := fixed_pieces geom.shape ref hp
  have hk := zero_lt_one.trans_le geom.one
  have hc := zero_lt_one.trans_le ref.one
  have hh : κ*C ≤ A := (show κ*C ≤ 2*κ*C from by
    linarith only [mul_nonneg hk.le hc.le]).trans geom.inverse
  exact ⟨b,he,hm,fun i => (hi i).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hh _) (massSq_nonneg _))⟩

end CNSAV.Domain
