import CNSAV.CellDivergence
import CNSAV.PolynomialDegree

/-! A discrete H(div) divergence is a discontinuous affine pressure. -/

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

/-- A quadratic vector polynomial has affine divergence. -/
theorem quadratic_div (hf : PolyField 2 f) : FEM.Polynomial 1 (divPoint f) := by
  have h (i : Fin 2) := (hf i).drop (axis i) (m := 1) (le_refl _)
  simp only [component_derivative hf.smooth] at h
  exact (h 0).add (h 1)

/-- The divergence of an RT₁ field satisfying the H₀(div) identity
belongs to the actual broken P₁ space. There is no continuity
restriction on the scalar coefficients across a shared edge. -/
theorem rt_divergence (m : NormalZero v p) (shape : RTShape mesh (rep v))
    (hq : Discontinuous mesh (coords Ω) Q) : ∃ a c, p=Q a c := by
  have h (i : Fin n) : ∃ a : Plane, ∃ c : ℝ,
      rep p =ᵐ[volume.restrict (interior (mesh.elem i).cell)] fun x => ⟪a,x⟫+c := by
    obtain ⟨y,hp,he⟩ := Cellwise.represent shape.quadratic i
    have d := (m.div_in.restrict (mesh.inside i)).congr isOpen_interior he
    have hd := quadratic_div hp
    obtain ⟨a,c,hac⟩ := hd.affine
    exact ⟨a,c,hac ▸ d.identify (smooth_divergence hp.smooth) isOpen_interior
      (rep_integrable _) hd.smooth.continuous⟩
  choose a c ha using h
  exact ⟨a,c,cell_ext (mesh := mesh) (fun i => (ha i).trans (hq a c i).symm)⟩

end CNSAV.Domain
