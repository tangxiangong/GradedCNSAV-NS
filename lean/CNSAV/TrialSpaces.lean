import CNSAV.SampledSpace

/-! Construction of the actual conforming velocity and pressure spaces.
Boundary and mean conditions are imposed on the Sobolev classes.
The polynomial constraints are imposed on open cells. -/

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
variable {e : Element} {L : Coordinates W Q} {u v w : W}
variable {V₀ : Submodule ℝ W} {Q₀ : Submodule ℝ Q}

/-- Linear, faithful velocity and pressure representatives. -/
structure Sampled (Ω : Polygon) (L : Coordinates W Q) : Prop where
  /-- Two Cartesian velocity components. -/
  vector : Samples Ω (fun z j x => L.value z x j)
  /-- Scalar pressure. -/
  scalar : Samples Ω (fun z (_ : Unit) => L.pressure z)

omit [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] in
private theorem zero_poly {T : Triangle} {f : Plane → ℝ} (he : f =ᵐ[volume] 0) :
    LocalPoly T k f :=
  ⟨_,(Polynomial.constant 0).mono (Nat.zero_le _),ae_restrict_of_ae he⟩

variable (s : Sampled Ω L)
include s
/-- Both choices include the zero field. -/
theorem Sampled.zero_velocity (mesh : Triangulation Ω n h A) (e : Element) :
    VelocityShape mesh e (L.value 0) := by
  cases e with
  | taylorHood => exact fun _ j => zero_poly (s.vector.zero j)
  | mini =>
    intro i j
    obtain ⟨f,hf,he⟩ := zero_poly (T := mesh.elem i) (k := 1) (s.vector.zero j)
    exact ⟨f,0,hf,by simpa using he⟩

/-- A linear combination preserves the local bubble coefficient
description as well as the quadratic polynomial condition. -/
theorem Sampled.combine_velocity (hu : VelocityShape mesh e (L.value u))
    (hv : VelocityShape mesh e (L.value v)) (a : ℝ) :
    VelocityShape mesh e (L.value (u+a • v)) := by
  cases e with
  | taylorHood =>
    intro i j
    exact (hu i j).combine (hv i j) a (s.vector.combine u v a j)
  | mini =>
    intro i j
    obtain ⟨f,c,hf,he⟩ := hu i j
    obtain ⟨g,b,hg,hd⟩ := hv i j
    refine ⟨_,c+a*b,hf.add (hg.scale a),?_⟩
    filter_upwards [ae_restrict_of_ae (s.vector.combine u v a j),he,hd] with z hz h₁ h₂
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz ⊢
    rw [hz,h₁,h₂]
    ring

/-- Physical velocity trial subspace for either element. -/
def Sampled.vel (s : Sampled Ω L) (X : Fields W) (mesh : Triangulation Ω n h A)
    (e : Element) : Submodule ℝ W :=
  linearClass (fun v => v ∈ X.dir ∧ VelocityShape mesh e (L.value v))
    ⟨X.dir.zero_mem,s.zero_velocity mesh e⟩
    (fun _ _ a b c => ⟨X.dir.add_mem a.1 (X.dir.smul_mem c b.1),s.combine_velocity a.2 b.2 c⟩)

/-- Mean-zero continuous piecewise affine pressures. Continuity across
interior edges is imposed by membership in the pressure H¹ space. -/
def Sampled.pres (s : Sampled Ω L) (Y : Pressures Q)
    (mesh : Triangulation Ω n h A) : Submodule ℝ Q :=
  linearClass (fun q => q ∈ Y.space ∧ ∀ i, LocalPoly (mesh.elem i) 1 (L.pressure q))
    ⟨Y.space.zero_mem,fun _ => zero_poly (s.scalar.zero ())⟩
    (fun u v a b c => ⟨Y.space.add_mem a.1 (Y.space.smul_mem c b.1),
      fun i => (a.2 i).combine (b.2 i) c (s.scalar.combine u v c ())⟩)

/-- The velocity subspace is finite-dimensional on any finite mesh. -/
theorem Sampled.finite_velocity (X : Fields W) (mesh : Triangulation Ω n h A)
    (e : Element) : FiniteDimensional ℝ (s.vel X mesh e) :=
  s.vector.finite mesh _ 3 (fun _ hx => VelocityShape.cubic hx.2)

/-- The pressure space is finite-dimensional as well. -/
theorem Sampled.finite_pressure (Y : Pressures Q) (mesh : Triangulation Ω n h A) :
    FiniteDimensional ℝ (s.pres Y mesh) :=
  s.scalar.finite mesh _ 1 (fun _ hx i _ => hx.2 i)

end CNSAV.FEM
