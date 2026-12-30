import CNSAV.WeakScalar
import CNSAV.MassComponents

/-! Interior and Dirichlet Sobolev spaces in the mass Hilbert spaces.
The gradient is represented only through its distributional graph. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}

/-- The scalar gradient, specified by the two distributional derivatives. -/
def ScalarGrad (b : Bool) (q : Scalar Ω) (v : Velocity Ω) :=
  ∀ j, Diff b j q (coord Ω j v)

/-- Linear graph of the scalar gradient in L². -/
theorem scalarGradient (Ω : Polygon) (b : Bool) : Graph (ScalarGrad (Ω := Ω) b) := by
  constructor
  · intro j
    rw [map_zero]
    exact (scalarGraph _ _ _).zero
  · intro u v g f hu hv a j
    rw [map_add,map_smul]
    exact (hu j).combine (hv j) a
  · intro u v w hv hw
    exact coord_ext (fun j => (hv j).unique (hw j))

/-- Full gradient with Cartesian components (i,j)=∂ⱼvᵢ. -/
def Grad (b : Bool) (v : Velocity Ω) (g : MatrixField Ω) :=
  ∀ i j : Fin 2, Diff b j (coord Ω i v) (coord Ω (i,j) g)

/-- Linear graph of the vector gradient. -/
theorem vectorGradient (Ω : Polygon) (b : Bool) : Graph (Grad (Ω := Ω) b) := by
  constructor
  · intro i j
    rw [map_zero,map_zero]
    exact (scalarGraph _ _ _).zero
  · intro u v g f hu hv a i j
    rw [map_add,map_smul,map_add,map_smul]
    exact (hu i j).combine (hv i j) a
  · intro u v w hv hw
    exact coord_ext (fun ⟨i,j⟩ => (hv i j).unique (hw i j))

/-- Scalar H¹, or H¹₀ when the derivative is tested after zero extension. -/
noncomputable def scalarFirst (Ω : Polygon) (b : Bool) := (scalarGradient Ω b).domain

/-- The weak scalar gradient on H¹. -/
noncomputable def gradQ (Ω : Polygon) := (scalarGradient Ω false).map

/-- Full H¹ with no trace restriction. -/
noncomputable def first (Ω : Polygon) := (vectorGradient Ω false).domain

/-- H¹₀ as the subspace of fields admitting the zero-extended weak
gradient on the entire plane. -/
noncomputable def dir (Ω : Polygon) := (vectorGradient Ω true).domain

/-- Weak velocity gradient on H¹, extended algebraically as a linear map. -/
noncomputable def grad (Ω : Polygon) := (vectorGradient Ω false).map

/-- The scalar divergence. -/
noncomputable def divergence (Ω : Polygon) := (trace Ω).comp (grad Ω)

/-- The jth weak partial derivative, as a velocity. -/
noncomputable def derivative (Ω : Polygon) (j : Fin 2) := (column Ω j).comp (grad Ω)

/-- The derivative of an H¹ function is unambiguous on the domain. -/
theorem grad_spec (hu : u ∈ first Ω) : Grad false u (grad Ω u) :=
  (vectorGradient Ω false).spec hu

/-- The zero extension identity also determines the interior gradient. -/
theorem Grad.interior (h : Grad true u g) : Grad false u g :=
  fun i j => (h i j).interior

/-- Embedding of the no-slip space into H¹. -/
theorem dir_first (Ω : Polygon) : dir Ω ≤ first Ω := by
  rintro _ ⟨g,hg⟩
  exact ⟨g,Grad.interior hg⟩

/-- The interior first derivatives extend by zero on no-slip fields. -/
theorem grad_zero_extension (hu : u ∈ dir Ω) : Grad true u (grad Ω u) := by
  obtain ⟨g,hg⟩ := hu
  rw [grad,(vectorGradient Ω false).eval (Grad.interior hg)]
  exact hg

/-- Components of the ordinary gradient define the scalar weak
derivatives of a representative of the velocity. -/
theorem grad_partial (hu : u ∈ first Ω) (i j : Fin 2) :
    Partial Ω.region (axis j) (fun z => rep u z i) (fun z => rep (grad Ω u) z (i,j)) := by
  intro φ hφ
  have ht := grad_spec hu i j φ hφ
  have h₁ := integral_congr_ae ((coord_rep (grad Ω u) (i,j)).mono
    (fun z he => congrArg (φ z * ·) he))
  have h₂ := integral_congr_ae ((coord_rep u i).mono
    (fun z he => congrArg (fderiv ℝ φ z (axis j) * ·) he))
  exact h₁.symm.trans (ht.trans (congrArg Neg.neg h₂))

/-- No-slip strong velocities with one more interior weak derivative.
No trace is imposed on the gradient. -/
noncomputable def strong (Ω : Polygon) : Submodule ℝ (Velocity Ω) :=
  dir Ω ⊓ ⨅ j : Fin 2, (first Ω).comap (derivative Ω j)

/-- Directional derivatives of a strong velocity belong to H¹. -/
theorem strong_derivative (hu : u ∈ strong Ω) (j : Fin 2) : derivative Ω j u ∈ first Ω :=
  (Submodule.mem_iInf (fun k => (first Ω).comap (derivative Ω k))).mp hu.2 j

/-- Scalar H² with no boundary restriction. -/
noncomputable def second (Ω : Polygon) : Submodule ℝ (Scalar Ω) :=
  scalarFirst Ω false ⊓ (first Ω).comap (gradQ Ω)

/-- Nonnegative norm on full H¹. -/
noncomputable def firstNorm (u : Velocity Ω) := ‖u‖+‖grad Ω u‖

/-- Sum norm on strong Dirichlet fields with two interior derivatives. -/
noncomputable def strongNorm (u : Velocity Ω) :=
  firstNorm u+‖grad Ω (derivative Ω 0 u)‖+‖grad Ω (derivative Ω 1 u)‖

/-- The H² norm controls mass. -/
theorem strong_lower (u : Velocity Ω) : ‖u‖ ≤ strongNorm u :=
  ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (le_add_of_nonneg_right (norm_nonneg _))).trans (le_add_of_nonneg_right (norm_nonneg _))

/-- Triangle inequality for the strong norm of a difference. -/
theorem strong_sub (u v : Velocity Ω) : strongNorm (u-v) ≤ strongNorm u+strongNorm v := by
  unfold strongNorm firstNorm
  simp only [map_sub]
  linarith only [norm_sub_le u v,norm_sub_le (grad Ω u) (grad Ω v),
    norm_sub_le (grad Ω (derivative Ω 0 u)) (grad Ω (derivative Ω 0 v)),
    norm_sub_le (grad Ω (derivative Ω 1 u)) (grad Ω (derivative Ω 1 v))]

end CNSAV.Domain
