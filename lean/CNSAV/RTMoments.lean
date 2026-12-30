import CNSAV.ElementProducts
import CNSAV.Helmholtz

/-! The RT₁ commuting argument. Matching normal moments and constant
cell moments are used with all discontinuous affine test functions.
The discrete divergence is then tested against itself. -/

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
variable {O : ScalarOps W Q}

/-- Endpoints in the positive reference boundary orientation. -/
noncomputable def side (j : Fin 3) : Plane × Plane :=
  if j=0 then (0,axis 0) else if j=1 then (axis 0,axis 1) else (axis 1,0)

/-- An oriented physical edge vector. -/
noncomputable def Triangle.edge (T : Triangle) (j : Fin 3) :=
  T.map (side j).2-T.map (side j).1

/-- The outward normal multiplied by edge length, correcting the
orientation of a negatively oriented element. -/
noncomputable def Triangle.normal (T : Triangle) (j : Fin 3) : Plane :=
  (if T.frame.toContinuousLinearMap.det<0 then (-1:ℝ) else 1) •
    ((T.edge j 1) • axis 0-(T.edge j 0) • axis 1)

/-- Physical edge parameterization. -/
noncomputable def Triangle.point (T : Triangle) (j : Fin 3) (t : ℝ) :=
  T.map (side j).1+t • T.edge j

/-- Normal moment on an edge for an affine scalar test. -/
noncomputable def faceMoment (T : Triangle) (v : Plane → Plane) (j : Fin 3)
    (a : Plane) (c : ℝ) :=
  ∫ t in (0:ℝ)..1, ⟪v (T.point j t),T.normal j⟫*(⟪a,T.point j t⟫+c)

/-- A constant vector moment on the element. -/
noncomputable def cellMoment (T : Triangle) (v : Plane → Plane) (a : Plane) :=
  ∫ x in interior T.cell, ⟪v x,a⟫

/-- Cellwise representation of the divergence pairing by Green's
formula. The vector traces are continuous representatives on each
closed element, and the scalar tests need not match across edges. -/
def CellGreen (mesh : Triangulation Ω n h A) (q : (Fin n → Plane) → (Fin n → ℝ) → Q)
    (v : Fin n → Plane → Plane) (g : Q) :=
  ∀ a c, ⟪g,q a c⟫=∑ i, ((∑ j, faceMoment (mesh.elem i) (v i) j (a i) (c i))-
    cellMoment (mesh.elem i) (v i) (a i))

/-- The moment equations of the RT₁ element. -/
structure Moments (mesh : Triangulation Ω n h A) (u v : Fin n → Plane → Plane) : Prop where
  /-- The normal moments agree for every affine edge test. -/
  face : ∀ i j a c, faceMoment (mesh.elem i) (u i) j a c=faceMoment (mesh.elem i) (v i) j a c
  /-- The two constant vector moments agree. -/
  cell : ∀ i a, cellMoment (mesh.elem i) (u i) a=cellMoment (mesh.elem i) (v i) a

/-- Equality of the two divergence pairings on the discontinuous P₁
space follows by integration by parts, cell by cell. -/
theorem Moments.commute {q : (Fin n → Plane) → (Fin n → ℝ) → Q}
    {u v : Fin n → Plane → Plane} {f g : Q}
    (m : Moments mesh u v) (hu : CellGreen mesh q u f) (hv : CellGreen mesh q v g)
    (a : Fin n → Plane) (c : Fin n → ℝ) : ⟪f,q a c⟫=⟪g,q a c⟫ := by
  rw [hu,hv]
  simp_rw [m.face,m.cell]

/-- Helmholtz characterization by testing against all H¹ gradients,
with the mean of the scalar test removed. -/
def HelmholtzTests (P : W →L[ℝ] W) (Y : Pressures Q) (O : ScalarOps W Q) :=
  ∀ v, P v=v ↔ ∀ q ∈ Y.space, ⟪v,O.grad q⟫=0

/-- A piecewise affine pressure, including discontinuous ones,
represented by its affine coefficients on each physical cell. -/
def Discontinuous (mesh : Triangulation Ω n h A) (L : Coordinates W Q)
    (q : (Fin n → Plane) → (Fin n → ℝ) → Q) :=
  ∀ a c i, L.pressure (q a c) =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
    (fun x => ⟪a i,x⟫+c i)

/-- Continuous representatives up to both sides of every edge. -/
def CellTraces (mesh : Triangulation Ω n h A) (L : Coordinates W Q) (u : W)
    (y : Fin n → Plane → Plane) :=
  ∀ i, ContinuousOn (y i) (mesh.elem i).cell ∧
    y i =ᵐ[volume.restrict (interior (mesh.elem i).cell)] L.value u

/-- Raw RT₁ interpolation of a single no-slip H² input. The two
approximation estimates are the standard RT interpolation estimates
of Girault and Raviart (1986), with no projection in the statement. -/
structure RTInterpolant (F : Forms X P M Q) (Y : Pressures Q) (O : ScalarOps W Q)
    (L : Coordinates W Q) (mesh : Triangulation Ω n h A) (u v : W) : Prop where
  /-- Unrestricted RT₁ polynomial shape. -/
  shape : RTShape mesh (L.value v)
  /-- Matching moments, local affine divergence, and the H₀(div)
  identity from the matching normal trace. -/
  moments : ∃ (q : (Fin n → Plane) → (Fin n → ℝ) → Q) (a : Fin n → Plane) (c : Fin n → ℝ)
      (y z : Fin n → Plane → Plane), Discontinuous mesh L q ∧ CellTraces mesh L u y ∧
      CellTraces mesh L v z ∧ Moments mesh y z ∧ CellGreen mesh q y (F.div u) ∧
      CellGreen mesh q z (q a c) ∧ ∀ w ∈ Y.space, ⟪v,O.grad w⟫= -⟪q a c,w⟫
  /-- First order using one derivative. -/
  first : ‖u-v‖ ≤ A*h*X.grad u
  /-- Second order using two derivatives. -/
  second : ‖u-v‖ ≤ A*h^2*X.hess u

/-- Solenoidality is derived from the moment equations. -/
theorem RTInterpolant.solenoidal (p : RTInterpolant F Y O L mesh u v)
    (helm : HelmholtzTests P Y O) (hu : u ∈ X.dir) (hs : P u=u) : P v=v := by
  obtain ⟨q,a,c,y,z,_,_,_,hm,hy,hz,hv⟩ := p.moments
  have h := hm.commute hy hz a c
  rw [F.zero _ hu hs,inner_zero_left,real_inner_self_eq_norm_sq,eq_comm,sq_eq_zero_iff,norm_eq_zero] at h
  exact (helm v).mpr (fun w hw => by rw [hv w hw,h,inner_zero_left,neg_zero])

/-- The canonical RT interpolator is available on all strong
Dirichlet velocities. Its arguments need not be solenoidal. -/
def RTInterpolation (F : Forms X P M Q) (Y : Pressures Q) (O : ScalarOps W Q)
    (L : Coordinates W Q) (mesh : Triangulation Ω n h A) :=
  ∀ u ∈ X.reg, ∃ v, RTInterpolant F Y O L mesh u v

/-- Both approximation orders for the RT projection on a regular
continuous solenoidal field. -/
theorem RTProjection.approx (rt : RTProjection L mesh P D)
    (helm : HelmholtzTests P Y O) (interp : RTInterpolation F Y O L mesh)
    (hu : u ∈ X.reg) (hs : P u=u) :
    ‖u-D u‖ ≤ A*h*X.grad u ∧ ‖u-D u‖ ≤ A*h^2*X.hess u := by
  obtain ⟨v,hv⟩ := interp u hu
  have h := rt.best u hv.shape (hv.solenoidal helm (X.regular hu) hs)
  exact ⟨h.trans hv.first,h.trans hv.second⟩

end CNSAV.FEM
