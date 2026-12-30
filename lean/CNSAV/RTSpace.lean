import CNSAV.TrialSpaces
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The divergence-free RT₁ space and its orthogonal projection on
the full ambient mass space, obtained by a finite-dimensional construction. -/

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

variable (s : Sampled Ω L)
include s

/-- The zero field is a broken RT₁ field. -/
theorem Sampled.rt_zero (mesh : Triangulation Ω n h A) :
    RTShape mesh (L.value 0) := by
  intro i
  have h : Polynomial 1 (fun _ => 0) := (Polynomial.constant 0).mono (by decide)
  refine ⟨_,h,fun j => ⟨_,h,?_⟩⟩
  simp only [mul_zero,add_zero]
  exact ae_restrict_of_ae (s.vector.zero j)

/-- The radial term in the local Raviart–Thomas description has
one common scalar coefficient across the vector components. -/
theorem Sampled.combine_rt (hu : RTShape mesh (L.value u))
    (hv : RTShape mesh (L.value v)) (a : ℝ) :
    RTShape mesh (L.value (u+a • v)) := by
  intro i
  obtain ⟨f,hf,h⟩ := hu i
  obtain ⟨g,hg,h'⟩ := hv i
  refine ⟨_,hf.add (hg.scale a),?_⟩
  intro j
  obtain ⟨p,hp,he⟩ := h j
  obtain ⟨q,hq,hd⟩ := h' j
  refine ⟨_,hp.add (hq.scale a),?_⟩
  filter_upwards [ae_restrict_of_ae (s.vector.combine u v a j),he,hd] with z hz h₁ h₂
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz ⊢
  rw [hz,h₁,h₂]
  ring

/-- The physically solenoidal broken RT₁ fields. The identity P v=v
imposes both zero weak divergence and the zero normal trace. -/
def Sampled.rt (s : Sampled Ω L) (P : W →L[ℝ] W) (mesh : Triangulation Ω n h A) :
    Submodule ℝ W :=
  linearClass (fun v => RTShape mesh (L.value v) ∧ P v=v)
    ⟨s.rt_zero _,map_zero _⟩
    (fun _ _ x y a => ⟨s.combine_rt x.1 y.1 a,by rw [map_add,map_smul,x.2,y.2]⟩)

/-- The constrained RT space is finite-dimensional. -/
theorem Sampled.rt_finite (P : W →L[ℝ] W) (mesh : Triangulation Ω n h A) :
    FiniteDimensional ℝ (s.rt P mesh) :=
  s.vector.finite mesh _ 2 (fun _ hx => RTShape.quadratic hx.1)

/-- The mass-orthogonal projection onto the solenoidal RT space. -/
noncomputable def Sampled.rtMap (s : Sampled Ω L) (P : W →L[ℝ] W)
    (mesh : Triangulation Ω n h A) : W →L[ℝ] W := by
  letI := s.rt_finite P mesh
  exact (s.rt P mesh).starProjection

/-- All three defining projection laws are consequences of orthogonal
projection. No divergence restriction is placed on its input. -/
theorem Sampled.rt_projection (P : W →L[ℝ] W) (mesh : Triangulation Ω n h A) :
    RTProjection L mesh P (s.rtMap P mesh) := by
  letI := s.rt_finite P mesh
  have h (x : W) : s.rtMap P mesh x ∈ s.rt P mesh := Submodule.starProjection_apply_mem _ _
  exact ⟨fun x => (h x).1,fun x => (h x).2,
    fun x y hy hp => (s.rt P mesh).starProjection_inner_eq_zero x y ⟨hy,hp⟩⟩

end CNSAV.FEM
