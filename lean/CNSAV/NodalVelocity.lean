import CNSAV.NodalBound
import CNSAV.ProjectedTest

/-! Vertex interpolation on the original domain and its application to compact smooth tests. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {f p : Plane → Plane} {M : ℝ} {T : Triangle}

/-- The nodal piecewise linear interpolant. The vertex data use
a continuous representative on the closed polygon, and the output
uses the same open-cell convention as the discrete velocity space. -/
def Nodal (mesh : Triangulation Ω n h A) (u v : Velocity Ω) :=
  ∃ f : Plane → Plane, ContinuousOn f (closure Ω.region) ∧ f =ᵐ[area Ω] u ∧
    ∀ i, ∃ p, PolyField 1 p ∧ rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] p ∧
      ∀ x ∈ vertices, p ((mesh.elem i).map x)=f ((mesh.elem i).map x)

/-- Ordinary P₁ nodal error on H²∩H¹₀, in the H¹ seminorm.
See Ciarlet (1978), Theorem 3.1.6, for affine families. -/
def VelocityInterpolation (mesh : Triangulation Ω n h A) :=
  ∀ u ∈ strong Ω, ∃ v ∈ dir Ω, Nodal mesh u v ∧
    ‖grad Ω (v-u)‖ ≤ A*h*strongNorm u

/-- Nodal interpolation supplies an affine velocity on every open triangle. -/
theorem Nodal.affine (a : Nodal mesh u v) : PiecePoly mesh 1 (rep v) := by
  obtain ⟨_,_,_,h⟩ := a
  intro i j
  obtain ⟨p,hp,he,_⟩ := h i
  exact ⟨_,hp j,he.mono fun _ hh => congrArg (fun z : Plane => z j) hh⟩

/-- Every vertex used for interpolation lies in the closed polygon. -/
theorem vertex_mem (mesh : Triangulation Ω n h A) (i : Fin n) {x : Plane} (hx : x ∈ vertices) :
    (mesh.elem i).map x ∈ closure Ω.region := by
  rw [← mesh.cover]
  exact mem_iUnion.mpr ⟨i,x,subset_convexHull ℝ vertices hx,rfl⟩

/-- A continuous representative and a smooth test in the same
mass class agree at all vertices. -/
theorem Test.trace_equal (hf : Test Ω f) (hp : ContinuousOn p (closure Ω.region))
    (he : p =ᵐ[area Ω] hf.mass) : EqOn p f (closure Ω.region) := by
  have h := Measure.eqOn_open_of_ae_eq (he.trans hf.mass_ae) Ω.isOpen
    (hp.mono subset_closure) hf.smooth.continuous.continuousOn
  exact h.of_subset_closure hp hf.smooth.continuous.continuousOn subset_closure Subset.rfl

/-- Derive the W¹,∞ gradient bound from the affine shape and
the three true vertex values of a smooth test. -/
theorem Nodal.gradient (geom : Geometry mesh κ C) (hk : 4*κ^2 ≤ A)
    (hf : Test Ω f) (a : Nodal mesh hf.mass v) (hv : v ∈ dir Ω) :
    normAt 0 (grad Ω v) ≤ A*normAt 0 (grad Ω hf.mass) := by
  obtain ⟨y,hy,he,hp⟩ := a
  have ha := (show 0 ≤ 4*κ^2 by positivity).trans hk
  have hm := normAt_nonneg 0 (grad Ω hf.mass)
  refine (sup_bound (x := grad Ω v) (mul_nonneg ha hm) (cells_ae mesh ?_)).2
  intro i
  obtain ⟨p,hp,hv',ht⟩ := hp i
  have hh := gradient_cell (dir_first _ hv) hp.smooth hv'
  have hb := nodal_bound (geom.shape i) hp (fun x hx =>
    (ht _ hx).trans (hf.trace_equal hy he (vertex_mem mesh i hx))) hm hf.lipschitz
  filter_upwards [hh,cell_rep mesh (grad Ω v) i] with x hx hz
  rw [← hz,hx]
  exact (hb x).trans (mul_le_mul_of_nonneg_right hk hm)

/-- All smooth test interpolation data for the uniform fixed-datum
construction and the first-step obstruction. -/
theorem VelocityInterpolation.tests (a : VelocityInterpolation mesh) (geom : Geometry mesh κ C)
    (hk : 4*κ^2 ≤ A) (hs : strong Ω ≤ bounded Ω) :
    TestInterpolation (fields hs) (coords Ω) mesh (core Ω Plane) := by
  constructor
  · intro z hz
    obtain ⟨f,hf,rfl⟩ := core_rep hz
    obtain ⟨v,hv,hn,he⟩ := a _ hf.strong
    exact ⟨v,hv,hn.affine,he,hn.gradient geom hk hf hv⟩
  · intro y hy v hv
    change normAt 0 (grad Ω (y-v)) ≤ _
    rw [map_sub]
    exact normAt_sub zero_le_one hy.2 hv.2

end CNSAV.Domain
