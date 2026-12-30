import CNSAV.RTAssembly

/-! Preserving the geometric mesh, the inf-sup test space and local estimates under enlargement of analytical constants. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {e : Element} {hs : strong Ω ≤ bounded Ω} {d : Representation (forms hs)}
    {p : Scalar Ω}
variable {β r : ℝ} {S : Sobolev (Velocity Ω)} {D K : Velocity Ω →L[ℝ] Velocity Ω}

/-- The actual inf-sup test functions and ratios are unchanged. -/
theorem InfSup.enlarge {mesh : Triangulation Ω n h κ} (a : InfSup mesh e β) (ha : κ ≤ A) :
    InfSup (mesh.enlarge ha) e β := by
  cases e <;> exact a

/-- Nonnegative squared mass on a cell. -/
theorem cellSquare_nonneg {E : Type*} [NormedAddCommGroup E] (mesh : Triangulation Ω n h A)
    (v : Mass Ω E) (i : Fin n) : 0 ≤ cellSquare mesh v i :=
  integral_nonneg fun _ => sq_nonneg _

private def original (mesh : Triangulation Ω n h A) (hκ : κ ≤ C)
    (shape : ∀ i, (mesh.elem i).Shape h κ) : Triangulation Ω n h C :=
  (show Triangulation Ω n h κ from { mesh with shape := shape }).enlarge hκ

/-- Increase the RT error constant without changing the cells,
fields, normal moments or zero normal trace. -/
theorem CanonicalFamily.enlarge (a : CanonicalFamily Ω κ C) (hκ : κ ≤ C)
    (hc : 1 ≤ C) (ha : C ≤ A) : CanonicalFamily Ω κ A := by
  intro n h mesh shape u hu
  obtain ⟨v,p,y,z,hv,hl,hy,hz,hm,h₁,h₂⟩ := a (original mesh hκ shape) shape _ hu
  have h₀ := zero_le_one.trans hc
  have hh := mesh.pos
  refine ⟨v,p,y,z,hv,hl,hy,hz,⟨hm.face,hm.cell⟩,fun i => (h₁ i).trans ?_,fun i => (h₂ i).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right ha hh.le) 2) (cellSquare_nonneg mesh _ _)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) 2)
      (add_nonneg (cellSquare_nonneg mesh _ _) (cellSquare_nonneg mesh _ _))

/-- A family constant for the three classical element interpolation
theorems may be enlarged uniformly, with no change of geometry. -/
theorem ElementTheory.enlarge (a : ElementTheory Ω κ C) (hκ : κ ≤ C)
    (hc : 1 ≤ C) (ha : C ≤ A) : ElementTheory Ω κ A := by
  constructor
  · intro n h mesh shape u hu
    obtain ⟨v,hv,hn,he⟩ := a.nodal (original mesh hκ shape) shape u hu
    exact ⟨v,hv,hn,he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha mesh.pos.le) ((norm_nonneg u).trans (strong_lower _)))⟩
  · intro n h mesh shape
    have b := a.scalar (original mesh hκ shape) shape
    constructor
    · intro p hp
      obtain ⟨q,hq,he⟩ := b.first p hp
      exact ⟨q,hq,he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha
        mesh.pos.le) (by positivity))⟩
    · intro p hp
      obtain ⟨q,hq,he⟩ := b.second p hp
      exact ⟨q,hq,he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha
        (sq_nonneg _)) ((scalarSecond Ω).nonneg _))⟩
  · exact CanonicalFamily.enlarge a.canonical hκ hc ha

/-- Enlarge the constant of the fixed-triangle extension theorem. -/
theorem enlarge_reference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (a : ReferenceExtension E r C) (ha : C ≤ A) :
    ReferenceExtension E r A := by
  intro hr u g hu
  exact ⟨(a hr u g hu).1,(a hr u g hu).2.trans
    (mul_le_mul_of_nonneg_right ha (add_nonneg (massSq_nonneg _) (massSq_nonneg _)))⟩

end CNSAV.Domain
