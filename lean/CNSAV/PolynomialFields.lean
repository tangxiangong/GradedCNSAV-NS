import CNSAV.PolynomialDimension

/-! Full vector polynomial spaces and their restriction along affine maps. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

variable {Ω : Polygon} {n k : ℕ} {h A : ℝ} {mesh : Triangulation Ω n h A}
    {T : Triangle} {ι : Type*} [Fintype ι]
    {p q : Plane → EuclideanSpace ℝ ι}

/-- A vector or tensor polynomial of total degree at most k. -/
def PolyField (k : ℕ) (p : Plane → EuclideanSpace ℝ ι) :=
  ∀ i, Polynomial k (fun x => p x i)

/-- Smoothness of the joint polynomial on the whole plane. -/
theorem PolyField.smooth (hp : PolyField k p) : ContDiff ℝ ∞ p :=
  (contDiff_piLp _).mpr (fun i => (hp i).smooth)

/-- Total degree is preserved by an affine pullback. -/
theorem Polynomial.pull {f : Plane → ℝ} (hf : Polynomial k f) (T : Triangle) :
    Polynomial k (f ∘ T.map) := by
  induction hf with
  | constant c => exact Polynomial.constant c
  | linear L =>
    rw [show ⇑L ∘ T.map=⇑(L.comp T.frame.toContinuousLinearMap)+(fun _ => L T.origin)
      from funext fun _ => map_add _ _ _]
    exact (Polynomial.linear _).add ((Polynomial.constant _).mono (by decide))
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | mono _ h a => exact a.mono h

omit [Fintype ι] in
/-- Polynomial pullback of a full field to the reference element. -/
theorem PolyField.pull (hp : PolyField k p) (T : Triangle) :
    PolyField k (p ∘ T.map) := fun i => (hp i).pull T

/-- Linear subspace of all vector or tensor polynomials of a fixed degree. -/
def polynomialFields (ι : Type*) [Fintype ι] (k : ℕ) :
    Submodule ℝ (Plane → EuclideanSpace ℝ ι) where
  carrier := {p | PolyField k p}
  zero_mem' _ := (Polynomial.constant _).mono (Nat.zero_le _)
  add_mem' {_ _} hp hq i := (hp i).add (hq i)
  smul_mem' a _ hp i := (hp i).scale a

/-- The field is determined by finitely many components in the
finite-dimensional kth power of the space of affine functions. -/
theorem polynomialFields_finite (ι : Type*) [Fintype ι] (k : ℕ) :
    FiniteDimensional ℝ (polynomialFields ι k) := by
  let C := (LinearMap.range affineForm)^k
  have hf : (LinearMap.range affineForm).FG := Module.Finite.iff_fg.mp inferInstance
  letI : FiniteDimensional ℝ C := Module.Finite.iff_fg.mpr (hf.pow k)
  let L : polynomialFields ι k →ₗ[ℝ] ι → C :=
    { toFun := fun z i => ⟨_,(z.property i).coefficients⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Finite.of_injective L
  intro x y h
  apply Subtype.ext
  funext t
  ext i
  exact congrFun (congrArg Subtype.val (congrFun h i)) t

/-- Componentwise local representatives, on all open elements. -/
def Cellwise (mesh : Triangulation Ω n h A) (k : ℕ)
    (f : Plane → EuclideanSpace ℝ ι) :=
  ∀ j i, LocalPoly (mesh.elem j) k (fun x => f x i)

/-- A single vector-valued polynomial represents the field on
each element, after intersecting the finitely many conull sets. -/
theorem Cellwise.represent (hp : Cellwise mesh k p) (j : Fin n) :
    ∃ f, PolyField k f ∧ p =ᵐ[volume.restrict (interior (mesh.elem j).cell)] f := by
  choose g hg he using hp j
  refine ⟨fun x => WithLp.toLp 2 (fun i => g i x),fun i => hg i,?_⟩
  filter_upwards [ae_all_iff.mpr he] with x hx
  ext i
  exact hx i

omit [Fintype ι] in
/-- Raising the degree bound preserves all local representatives. -/
theorem Cellwise.mono {l : ℕ} (hp : Cellwise mesh k p) (h : k ≤ l) :
    Cellwise mesh l p := by
  intro j i
  obtain ⟨f,hf,he⟩ := hp j i
  exact ⟨_,hf.mono h,he⟩

end CNSAV.FEM
