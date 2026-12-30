import CNSAV.PolynomialDimension

/-! Linear coordinates modulo null sets. Injection into finitely many
local coefficient spaces proves finite-dimensionality even with global
constraints on the representatives. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff

variable {Ω : Polygon} {n k l : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {f g : Plane → ℝ} {u v : Plane → Plane}
variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {L : E → ι → Plane → ℝ}

/-- An injective realization of an abstract vector in L² by scalar
component functions, with operations interpreted almost everywhere. -/
structure Samples (Ω : Polygon) (L : E → ι → Plane → ℝ) : Prop where
  /-- Representatives of sums. -/
  add : ∀ x y j, L (x+y) j =ᵐ[volume] L x j+L y j
  /-- Representatives of scalar multiples. -/
  smul : ∀ (a : ℝ) x j, L (a • x) j =ᵐ[volume] a • L x j
  /-- The equivalence class on the domain determines the vector. -/
  ext : ∀ x y, (∀ j, L x j =ᵐ[volume.restrict Ω.region] L y j) → x=y

variable (s : Samples Ω L)
include s

/-- Zero has zero representative up to a null set. -/
theorem Samples.zero (j : ι) : L 0 j =ᵐ[volume] 0 := by simpa using s.smul 0 0 j

/-- One local component of a trial function is a linear function
of the trial vector in the space of a.e. classes. -/
noncomputable def Samples.restrict (s : Samples Ω L) (T : Triangle) (j : ι) :
    E →ₗ[ℝ] Germ (ae (volume.restrict (interior T.cell))) ℝ where
  toFun x := T.germ (L x j)
  map_add' x y := by rw [← map_add]; exact Germ.coe_eq.mpr (ae_restrict_of_ae (s.add x y j))
  map_smul' a x := by
    simp only [RingHom.id_apply,← map_smul]
    exact Germ.coe_eq.mpr (ae_restrict_of_ae (s.smul a x j))

/-- Finite dimension for any linear trial space with uniformly bounded
polynomial degree on each element, including a constrained subspace. -/
theorem Samples.finite [Finite ι] (mesh : Triangulation Ω n h A)
    (V : Submodule ℝ E) (k : ℕ)
    (poly : ∀ x ∈ V, ∀ i j, LocalPoly (mesh.elem i) k (L x j)) :
    FiniteDimensional ℝ V := by
  classical
  letI := Fintype.ofFinite ι
  letI (i : Fin n) := (mesh.elem i).finite_coefficients k
  let c (i : Fin n) (j : ι) : V →ₗ[ℝ] (mesh.elem i).coefficients k :=
    ((s.restrict (mesh.elem i) j).comp V.subtype).codRestrict _ (fun x => (poly _ x.prop i j).germ)
  let f := LinearMap.pi (fun i => LinearMap.pi (c i))
  apply FiniteDimensional.of_injective f
  intro x y he
  refine Subtype.ext (s.ext x y (fun j => mesh.germ_ext ?_))
  intro i
  exact congrArg Subtype.val (congrFun (congrFun he i) j)

omit s in
/-- The space of piecewise scalar polynomials of a fixed degree
is closed under almost-everywhere linear combinations. -/
theorem LocalPoly.combine {y : Plane → ℝ} (hf : LocalPoly T k f) (hg : LocalPoly T k g)
    (a : ℝ) (he : y =ᵐ[volume] f+a • g) : LocalPoly T k y := by
  obtain ⟨p,hp,hf⟩ := hf
  obtain ⟨q,hq,hg⟩ := hg
  refine ⟨_,hp.add (hq.scale a),?_⟩
  filter_upwards [ae_restrict_of_ae he,hf,hg] with x hx h₁ h₂
  simp [hx,h₁,h₂]

/-- Linear combination law for the selected representatives. -/
theorem Samples.combine (x y : E) (a : ℝ) (j : ι) :
    L (x+a • y) j =ᵐ[volume] L x j+a • L y j := by
  filter_upwards [s.add x (a • y) j,s.smul a y j] with z h₁ h₂
  simpa [Pi.add_apply,h₂] using h₁

/-- A linear class of representatives gives a genuine subspace.
Only closure under zero and x+c·y is needed. -/
def linearClass (P : E → Prop) (hz : P 0)
    (hc : ∀ x y, P x → P y → ∀ c : ℝ, P (x+c • y)) : Submodule ℝ E where
  carrier := {x | P x}
  zero_mem' := hz
  add_mem' hx hy := by simpa using hc _ _ hx hy 1
  smul_mem' a _ hx := by simpa using hc _ _ hz hx a

end CNSAV.FEM
