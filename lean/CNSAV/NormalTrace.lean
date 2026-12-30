import CNSAV.DiscontinuousTests
import CNSAV.WeakParts

/-! The H₀(div) identity, its restrictions and the ordinary element Green formula. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {p : Scalar Ω} {f : Plane → Plane} {φ : Plane → ℝ} {T : Triangle}
    {a : Fin n → Plane} {c : Fin n → ℝ}
    {Y : Fin n → Plane → Plane} {Q : (Fin n → Plane) → (Fin n → ℝ) → Scalar Ω}
variable {O : Set Plane} {δ : Plane → ℝ}

/-- Distributional divergence on an open subset of the plane. -/
def DivIn (O : Set Plane) (f : Plane → Plane) (δ : Plane → ℝ) :=
  ∀ φ, TestOn O φ → (∫ x, φ x*δ x)= -(∫ x, ⟪nabla φ x,f x⟫)

/-- H(div) field with zero weak normal trace and prescribed divergence. -/
def NormalZero (u : Velocity Ω) (q : Scalar Ω) :=
  ∀ p ∈ scalarFirst Ω false, ⟪u,gradQ Ω p⟫= -⟪q,p⟫

/-- All no-slip fields have the prescribed normal trace. -/
theorem normal_dir (hd : TraceDensity Ω) (hu : u ∈ dir Ω) :
    NormalZero u (divergence Ω u) := by
  intro p hp
  rw [real_inner_comm,pressure_parts hd hp hu,real_inner_comm _ p]

/-- Inside the polygon the H₀(div) identity implies the ordinary
distributional divergence equation. -/
theorem NormalZero.div_in (a : NormalZero u q) : DivIn Ω.region (rep u) (rep q) := by
  intro φ hφ
  have ht : Test Ω φ := ⟨hφ.1,hφ.2.2⟩
  have hh := a _ ⟨_,ht.scalar_grad false⟩
  rw [real_inner_comm,ht.gradQ,rep_pair,real_inner_comm _ q,ht.pair] at hh
  rw [← neg_eq_iff_eq_neg.mpr hh]
  exact congrArg Neg.neg (integral_congr_ae (ht.nabla.representative.mono
    (fun x h => congrArg (fun z => ⟪z,rep u x⟫) h)))

/-- The distributional equation holds inside each element. -/
theorem DivIn.restrict {U : Set Plane} (d : DivIn O f δ) (h : U ⊆ O) :
    DivIn U f δ := fun _ hφ => d _ ⟨hφ.1,hφ.2.1,hφ.2.2.trans h⟩

/-- Use any almost-everywhere representative on the test domain. -/
theorem DivIn.congr {g : Plane → Plane} (d : DivIn O f δ) (ho : IsOpen O)
    (he : f =ᵐ[volume.restrict O] g) : DivIn O g δ := by
  intro φ hφ
  rw [d _ hφ]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' ho.measurableSet).mp he] with x hx
  by_cases hu : x ∈ O
  · rw [hx hu]
  · have hz : fderiv ℝ φ x=0 := by
      by_contra hn
      exact hu (hφ.2.2 (support_fderiv_subset ℝ hn))
    have ha : nabla φ x=0 := by ext i; simp [hz]
    rw [ha,inner_zero_left,inner_zero_left]

/-- Green's formula on a single nondegenerate triangle for a
continuous H(div) field and the affine test x ↦ a·x+c. The normal
is multiplied by edge length in the unit-interval parametrization.
See Girault–Raviart (1986), I.2, Green formula for the normal trace. -/
def TriangleGreen :=
  ∀ (T : Triangle) (f : Plane → Plane) (δ : Plane → ℝ), ContinuousOn f T.cell →
    MemLp f 2 (volume.restrict (interior T.cell)) →
    MemLp δ 2 (volume.restrict (interior T.cell)) → DivIn (interior T.cell) f δ →
    ∀ (a : Plane) (c : ℝ), (∫ x in interior T.cell, δ x*(⟪a,x⟫+c))=
      (∑ j, faceMoment T f j a c)-cellMoment T f a

/-- Transfer the single-cell identity to the mixed discrete
pairing, checking both mass conditions and the divergence equation. -/
theorem NormalZero.cell_green (a : NormalZero u p) (gf : TriangleGreen)
    (hq : Discontinuous mesh (coords Ω) Q) (hy : CellTraces mesh (coords Ω) u Y) :
    CellGreen mesh Q Y p := by
  intro b c
  rw [discontinuous_pair hq]
  apply Finset.sum_congr rfl
  intro i _
  have h {E : Type} [NormedAddCommGroup E] (v : Mass Ω E) :
      MemLp (rep v) 2 (volume.restrict (interior (mesh.elem i).cell)) :=
    (memLp_two_iff_integrable_sq_norm (rep_measurable v).aestronglyMeasurable).mpr
      (cell_integrable v mesh i)
  have he : Y i =ᵐ[volume.restrict (interior (mesh.elem i).cell)] rep u := (hy i).2
  exact gf _ _ _ (hy i).1 ((h u).ae_eq he.symm)
    (h p)
    ((a.div_in.restrict (mesh.inside i)).congr isOpen_interior he.symm) _ _

end CNSAV.Domain
