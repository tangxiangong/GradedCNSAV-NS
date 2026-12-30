import CNSAV.SmoothCore

/-! Classical and distributional derivatives agree on compactly
supported smooth tests. In particular, these fields lie in the
strong Dirichlet space with bounded gradient. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}

/-- Transport a classical differentiation formula to two mass
classes, with zero extension and an arbitrary test region. -/
theorem diff_of_classical {p q : Scalar Ω} (b : Bool)
    (hf : ContDiff ℝ ∞ φ) (he : rep p =ᵐ[volume] φ)
    (hd : rep q =ᵐ[volume] (fun z => fderiv ℝ φ z (axis j))) :
    Diff b j p q := by
  intro η hη
  have h := classical_partial hf (axis j) η hη
  have h₁ := integral_congr_ae (hd.mono (fun z hz => congrArg (η z * ·) hz))
  have h₂ := integral_congr_ae (he.mono
    (fun z hz => congrArg (fderiv ℝ η z (axis j) * ·) hz))
  exact h₁.trans (h.trans (congrArg Neg.neg h₂.symm))

/-- Coordinates of a Euclidean-valued smooth mass test. -/
theorem Test.coord {ι : Type*} [Fintype ι] {f : Plane → EuclideanSpace ℝ ι}
    (hf : Test Ω f) (j : ι) :
    rep (Domain.coord Ω j hf.mass) =ᵐ[volume] (fun z => f z j) :=
  (coord_rep hf.mass j).trans
    (hf.representative.mono (fun _ he => congrArg (fun a : EuclideanSpace ℝ ι => a j) he))

/-- Classical gradient of a scalar function. -/
noncomputable def nabla (φ : Plane → ℝ) (z : Plane) : Plane :=
  WithLp.toLp 2 (fun j => fderiv ℝ φ z (axis j))

/-- Classical Jacobian in the component-direction convention. -/
noncomputable def jacobian (f : Plane → Plane) (z : Plane) : Tensor :=
  WithLp.toLp 2 (fun ij => fderiv ℝ f z (axis ij.2) ij.1)

/-- The jth component of the classical gradient. -/
@[simp] theorem nabla_apply (φ : Plane → ℝ) (z : Plane) (j : Fin 2) :
    nabla φ z j=fderiv ℝ φ z (axis j) := rfl

/-- A component of the classical Jacobian. -/
@[simp] theorem jacobian_apply (f : Plane → Plane) (z : Plane) (i j : Fin 2) :
    jacobian f z (i,j)=fderiv ℝ f z (axis j) i := rfl

/-- Differentiating a Cartesian component is the same as
extracting that component of the derivative. -/
theorem component_derivative (hf : ContDiff ℝ ∞ f) (i : Fin 2) (z x : Plane) :
    fderiv ℝ (fun z => f z i) z x=fderiv ℝ f z x i := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
    (hf.differentiable (by simp) z).hasFDerivAt
  exact congrArg (fun L : Plane →L[ℝ] ℝ => L x) h.fderiv

/-- Smooth scalar gradients stay in the same core. -/
theorem Test.nabla (hφ : Test Ω φ) : Test Ω (nabla φ) := by
  refine ⟨(contDiff_piLp _).mpr (fun j => (hφ.along (axis j)).smooth),?_⟩
  apply (support_under (f := fderiv ℝ φ) ?_).trans
    ((tsupport_fderiv_subset ℝ).trans hφ.inside)
  intro z hz
  ext j
  simp [hz]

/-- Smooth vector gradients have compact support inside Ω. -/
theorem Test.jacobian (hf : Test Ω f) : Test Ω (jacobian f) := by
  refine ⟨(contDiff_piLp _).mpr (fun ⟨i,j⟩ =>
    (contDiff_piLp _).mp (hf.along (axis j)).smooth i),?_⟩
  apply (support_under (f := fderiv ℝ f) ?_).trans
    ((tsupport_fderiv_subset ℝ).trans hf.inside)
  intro z hz
  ext ⟨i,j⟩
  simp [hz]

/-- Scalar gradient in the graph, with either choice of test region. -/
theorem Test.scalar_grad (hφ : Test Ω φ) (b : Bool) :
    ScalarGrad b hφ.mass hφ.nabla.mass :=
  fun j => diff_of_classical b hφ.smooth hφ.representative (hφ.nabla.coord j)

/-- The mass realization of the classical scalar gradient. -/
theorem Test.gradQ (hφ : Test Ω φ) : Domain.gradQ Ω hφ.mass=hφ.nabla.mass :=
  (scalarGradient Ω false).eval (hφ.scalar_grad false)

/-- A smooth vector field satisfies the zero-extension graph identity. -/
theorem Test.gradient (hf : Test Ω f) : Grad true hf.mass hf.jacobian.mass := by
  intro i j
  apply diff_of_classical true ((contDiff_piLp _).mp hf.smooth i) (hf.coord i)
  refine (hf.jacobian.coord (i,j)).trans (Eventually.of_forall ?_)
  exact fun z => (component_derivative hf.smooth i z (axis j)).symm

/-- No-slip condition of a smooth compactly supported field. -/
theorem Test.dir (hf : Test Ω f) : hf.mass ∈ Domain.dir Ω := ⟨_,hf.gradient⟩

/-- The interior weak gradient is the classical Jacobian. -/
theorem Test.grad (hf : Test Ω f) : Domain.grad Ω hf.mass=hf.jacobian.mass :=
  (vectorGradient Ω false).eval hf.gradient.interior

/-- Each partial derivative in mass coincides with the smooth test
obtained by differentiating in the corresponding direction. -/
theorem Test.column (hf : Test Ω f) (j : Fin 2) :
    derivative Ω j hf.mass=(hf.along (axis j)).mass := by
  rw [derivative,LinearMap.comp_apply,hf.grad]
  apply coord_ext
  intro i
  rw [coord_column]
  exact rep_ext (ae_restrict_of_ae ((hf.jacobian.coord (i,j)).trans
    ((hf.along (axis j)).coord i).symm))

/-- All smooth tests are strong Dirichlet fields. -/
theorem Test.strong (hf : Test Ω f) : hf.mass ∈ Domain.strong Ω := by
  refine ⟨hf.dir,(Submodule.mem_iInf _).mpr ?_⟩
  intro j
  change derivative Ω j hf.mass ∈ first Ω
  rw [hf.column]
  exact dir_first _ (hf.along (axis j)).dir

/-- Regularity required by the initial comparisons, for the whole core. -/
theorem core_strong (Ω : Polygon) : core Ω Plane ≤ strong Ω := by
  intro u hu
  obtain ⟨_,h,rfl⟩ := core_rep hu
  exact h.strong

/-- The gradients of compactly supported smooth tests are bounded. -/
theorem core_gradient (hu : u ∈ core Ω Plane) : grad Ω u ∈ finiteAt Ω Tensor 0 := by
  obtain ⟨_,hf,rfl⟩ := core_rep hu
  rw [hf.grad]
  exact hf.jacobian.finite 0

end CNSAV.Domain
