import CNSAV.PhysicalStream
import CNSAV.CellAssembly

/-! Mean subtraction in the two orders of continuous affine pressure approximation. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {e : Element} {hs : strong Ω ≤ bounded Ω} {d : Representation (forms hs)}
    {p : Scalar Ω}

/-- Scalar conforming P₁ functions without pressure normalization. -/
def AffineScalar (mesh : Triangulation Ω n h A) (q : Scalar Ω) :=
  q ∈ scalarFirst Ω false ∧ ∀ i, LocalPoly (mesh.elem i) 1 (rep q)

/-- Standard continuous P₁ approximation in mass, at scalar orders
one and two, with neither a trace nor a mean constraint. See
Scott–Zhang (1990), Section 4, on simplicial meshes. -/
structure ScalarInterpolation (mesh : Triangulation Ω n h A) : Prop where
  /-- Order one, valid even if point evaluation is unavailable. -/
  first : ∀ p ∈ scalarFirst Ω false, ∃ q, AffineScalar mesh q ∧
    ‖p-q‖ ≤ A*h*(‖p‖+‖gradQ Ω p‖)
  /-- Order two with no boundary condition. -/
  second : ∀ p ∈ second Ω, ∃ q, AffineScalar mesh q ∧ ‖p-q‖ ≤ A*h^2*secondNorm p

/-- The normalized pressure space contains all continuous affine
fields with zero mean, and the constant is affine on each element. -/
theorem constant_affine (mesh : Triangulation Ω n h A) : AffineScalar mesh (constantOne Ω) := by
  refine ⟨⟨_,constant_gradient Ω⟩,fun i => ⟨_,(FEM.Polynomial.constant 1).mono (by decide),?_⟩⟩
  exact (cell_rep mesh (constantOne Ω) i).trans (ae_restrict_of_ae_restrict_of_subset
    (mesh.inside i) (memLp_const (μ := area Ω) (p := 2) (1:ℝ)).coeFn_toLp)

/-- Correct the pressure mean by the orthogonal projection. This
does not increase the error to any mean-zero scalar and preserves
all local polynomial constraints. -/
theorem AffineScalar.correct (a : AffineScalar mesh q)
    (s : Spaces d.pair (pressure Ω) (coords Ω) mesh e) (hp : p ∈ meanZero Ω) :
    ∃ z ∈ d.pair.pres, ‖p-z‖ ≤ ‖p-q‖ := by
  let Z := Submodule.span ℝ {constantOne Ω}
  let z := Zᗮ.starProjection q
  have he : z=q-Z.starProjection q := by
    rw [show z=Zᗮ.starProjection q from rfl,Submodule.starProjection_orthogonal]
    rfl
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (Z.starProjection_apply_mem q)
  have h : z=q+(-c) • constantOne Ω := by rw [he,← hc,neg_smul,sub_eq_add_neg]
  refine ⟨z,(s.pressure z).mpr ⟨⟨?_,Zᗮ.starProjection_apply_mem q⟩,?_⟩,?_⟩
  · rw [h]
    exact (scalarFirst Ω false).add_mem a.1
      ((scalarFirst Ω false).smul_mem _ (constant_affine mesh).1)
  · intro i
    rw [h]
    exact (a.2 i).combine ((constant_affine mesh).2 i) _
      ((sampled (grad Ω)).scalar.combine q (constantOne Ω) (-c) ())
  · have hm := Zᗮ.norm_starProjection_apply_le (p-q)
    change p ∈ Zᗮ at hp
    rw [map_sub,Submodule.starProjection_eq_self_iff.mpr hp] at hm
    exact hm

/-- The two approximation orders after imposing the actual
pressure normalization and finite element constraints. -/
theorem ScalarInterpolation.normalized (a : ScalarInterpolation mesh)
    (s : Spaces d.pair (pressure Ω) (coords Ω) mesh e) :
    (∀ p ∈ (pressure Ω).space, ∃ q ∈ d.pair.pres,
      ‖p-q‖ ≤ A*h*(pressure Ω).cost p) ∧ PotentialApprox d.pair (operators Ω) h A := by
  constructor
  · intro p hp
    obtain ⟨q,hq,he⟩ := a.first p hp.1
    obtain ⟨z,hz,hh⟩ := hq.correct s hp.2
    exact ⟨z,hz,hh.trans he⟩
  · intro p hp
    obtain ⟨q,hq,he⟩ := a.second p hp.1
    obtain ⟨z,hz,hh⟩ := hq.correct s hp.2
    exact ⟨z,hz,hh.trans he⟩

end CNSAV.Domain
