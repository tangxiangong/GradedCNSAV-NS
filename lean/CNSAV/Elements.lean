import CNSAV.PartialDerivative
import CNSAV.Stationary

/-! The physical Taylor–Hood, MINI and Raviart–Thomas spaces. Membership
in H¹ enforces matching traces of the piecewise velocity and pressure.
The RT subspace is cut out by the continuous solenoidal condition. -/

namespace CNSAV.FEM
open Spatial
open scoped RealInnerProductSpace

variable {W M Q H V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Fields W} {K P : W →L[ℝ] W} {J : H ≃L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
    {C A h : ℝ}
open Set MeasureTheory Filter
variable {Ω : Polygon} {n k : ℕ} {mesh : Triangulation Ω n h A}
    {F : Forms X P M Q} {E : Pair F J ι} {Y : Pressures Q} {D : W →L[ℝ] W}

/-- Tensor values with the Euclidean (Frobenius) norm. -/
abbrev Tensor := EuclideanSpace ℝ (Fin 2 × Fin 2)

/-- Measurable representatives in the ambient mass and pressure spaces,
including the weak velocity gradient. They are extended by zero. -/
structure Coordinates (W Q : Type*) where
  /-- Velocity representative. -/
  value : W → Plane → Plane
  /-- Gradient representative with indices (component, derivative). -/
  gradient : W → Plane → Tensor
  /-- Pressure representative. -/
  pressure : Q → Plane → ℝ

/-- The two admissible mixed pairs. -/
inductive Element
  /-- Quadratic velocities and linear pressures. -/
  | taylorHood
  /-- Linear velocities enriched by a cubic bubble and linear pressures. -/
  | mini

/-- Local velocity condition for the chosen element. -/
def VelocityShape (mesh : Triangulation Ω n h A) (e : Element) (u : Plane → Plane) :=
  match e with
  | .taylorHood => PiecePoly mesh 2 u
  | .mini => ∀ i j, ∃ f c, Polynomial 1 f ∧
      (fun x => u x j) =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
        (fun x => f x+c*(mesh.elem i).bubble x)

/-- The physical broken RT₁ condition P₁²+xP₁, before imposing
continuity of the normal flux and solenoidality. -/
def RTShape (mesh : Triangulation Ω n h A) (u : Plane → Plane) :=
  ∀ i, ∃ f, Polynomial 1 f ∧ ∀ j, ∃ g, Polynomial 1 g ∧
    (fun x => u x j) =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
      (fun x => g x+x j*f x)

/-- Characterization of both mixed spaces with full boundary and
normalization conditions. -/
structure Spaces (E : Pair F J ι) (Y : Pressures Q) (L : Coordinates W Q)
    (mesh : Triangulation Ω n h A) (e : Element) : Prop where
  /-- Taylor–Hood or MINI velocity with zero boundary trace. -/
  velocity : ∀ v, v ∈ E.vel ↔ v ∈ X.dir ∧ VelocityShape mesh e (L.value v)
  /-- Continuous piecewise affine pressures, normalized by zero mean. -/
  pressure : ∀ q, q ∈ E.pres ↔ q ∈ Y.space ∧
    ∀ i, LocalPoly (mesh.elem i) 1 (L.pressure q)

/-- The actual ambient orthogonal RT projection, characterized on
all L² data without a divergence assumption on its input. -/
structure RTProjection (L : Coordinates W Q) (mesh : Triangulation Ω n h A)
    (P D : W →L[ℝ] W) : Prop where
  /-- Piecewise RT₁ membership. -/
  localShape : ∀ x, RTShape mesh (L.value (D x))
  /-- Continuous solenoidality, including zero normal boundary trace. -/
  solenoidal : ∀ x, P (D x)=D x
  /-- Orthogonality to the entire admissible RT subspace. -/
  test : ∀ x y, RTShape mesh (L.value y) → P y=y → ⟪x-D x,y⟫=0

variable {e : Element} {L : Coordinates W Q} {v : W}

omit [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] in
/-- Piecewise cubic bound for a velocity before taking the kernel. -/
theorem VelocityShape.cubic {f : Plane → Plane} (hf : VelocityShape mesh e f) :
    PiecePoly mesh 3 f := by
  cases e with
  | taylorHood => exact (show PiecePoly mesh 2 f from hf).mono (by decide)
  | mini =>
    intro i j
    obtain ⟨p,c,hp,he⟩ := hf i j
    exact ⟨_,(hp.mono (by decide : 1 ≤ 3)).add ((mesh.elem i).bubble_poly.scale c),he⟩

/-- All admissible discrete velocities are at most piecewise cubic. -/
theorem Spaces.cubic (s : Spaces E Y L mesh e) (hv : v ∈ E.vel) :
    PiecePoly mesh 3 (L.value v) :=
  (((s.velocity v).mp hv).2).cubic

/-- Both mixed pairs contain every conforming affine velocity. -/
theorem Spaces.affine (s : Spaces E Y L mesh e) (hv : v ∈ X.dir)
    (hp : PiecePoly mesh 1 (L.value v)) : v ∈ E.vel := by
  refine (s.velocity v).mpr ⟨hv,?_⟩
  cases e with
  | taylorHood => exact hp.mono (by decide)
  | mini =>
    intro i j
    obtain ⟨f,hf,he⟩ := hp i j
    exact ⟨f,0,hf,by simpa using he⟩

/-- The unrestricted RT₁ shape has degree at most two. -/
theorem RTShape.quadratic {u : Plane → Plane} (h : RTShape mesh u) :
    PiecePoly mesh 2 u := by
  intro i j
  obtain ⟨f,hf,hg⟩ := h i
  obtain ⟨g,hg,he⟩ := hg j
  exact ⟨_,(hg.mono (by decide : 1 ≤ 2)).add ((Polynomial.coordinate j).mul hf),he⟩

/-- Every open element is contained in the physical polygon. -/
theorem Triangulation.inside (mesh : Triangulation Ω n h A) (i : Fin n) :
    interior (mesh.elem i).cell ⊆ Ω.region := by
  have h : (mesh.elem i).cell ⊆ closure Ω.region := mesh.cover ▸ subset_iUnion (fun j => (mesh.elem j).cell) i
  have he := Ω.convex.interior_closure_eq_interior_of_nonempty_interior
    (show (interior Ω.region).Nonempty by rw [Ω.isOpen.interior_eq]; exact Ω.nonempty)
  rw [Ω.isOpen.interior_eq] at he
  exact (interior_mono h).trans he.subset

end CNSAV.FEM
