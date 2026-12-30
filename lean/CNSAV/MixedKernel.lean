import CNSAV.RTSpace

/-! Mass and Dirichlet coordinates for the actual discrete kernel.
The kernel is cut out by all discrete pressures. Its gradient range
carries the inherited Hilbert structure of the tensor mass space. -/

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

/-- Physical space of discrete velocities with vanishing divergence
against all discrete pressures. -/
def mixedKernel (F : Forms X P M Q) (V₀ : Submodule ℝ W) (Q₀ : Submodule ℝ Q) :
    Submodule ℝ W :=
  linearClass (fun v => v ∈ V₀ ∧ ∀ q ∈ Q₀, ⟪q,F.div v⟫=0)
    ⟨V₀.zero_mem,by simp⟩ (by
      intro x y hx hy a
      refine ⟨V₀.add_mem hx.1 (V₀.smul_mem a hy.1),?_⟩
      intro q hq
      rw [map_add,map_smul,inner_add_right,real_inner_smul_right,hx.2 q hq,hy.2 q hq]
      ring)

/-- Dirichlet gradient restricted to an arbitrary linear subspace. -/
def gradientOn (F : Forms X P M Q) (V₀ : Submodule ℝ W) := F.grad.comp V₀.subtype

/-- Poincaré makes the gradient faithful on every conforming
subspace, including the kernel with its full pressure constraint. -/
theorem gradientOn_injective (F : Forms X P M Q) (dir : V₀ ≤ X.dir)
    (pc : ∀ x ∈ X.dir, ‖x‖ ≤ C*X.grad x) : Function.Injective (gradientOn F V₀) := by
  intro v w h
  have hv := dir (V₀.sub_mem v.prop w.prop)
  have he := pc _ hv
  rw [← F.norm _ hv,map_sub,show F.grad v=F.grad w from h,sub_self,norm_zero,mul_zero] at he
  exact Subtype.ext (sub_eq_zero.mp (norm_le_zero_iff.mp he))

/-- A finite element realization inside the actual mass spaces.
The second coordinate system is for Dirichlet energy. -/
structure Representation (F : Forms X P M Q) where
  /-- The embedded discrete velocity space. -/
  mass : Submodule ℝ W
  /-- Gradient range, with the tensor mass inner product. -/
  energy : Submodule ℝ M
  /-- Finite dimension of the mass space. -/
  finiteMass : FiniteDimensional ℝ mass
  /-- Finite dimension of the gradient space. -/
  finiteEnergy : FiniteDimensional ℝ energy
  /-- Identification from gradient coordinates to velocities. -/
  identify : energy ≃L[ℝ] mass
  /-- Mixed constraint and energy identity in the two representations. -/
  pair : Pair F identify mass.subtypeₗᵢ

attribute [instance] Representation.finiteMass Representation.finiteEnergy

/-- Both Hilbert coordinate systems exist for the chosen pair. Only
ordinary Poincaré is needed to equip the kernel with its second norm. -/
theorem Sampled.representation (s : Sampled Ω L) (F : Forms X P M Q)
    (mesh : Triangulation Ω n h A) (e : Element) (Y : Pressures Q)
    (pc : ∀ x ∈ X.dir, ‖x‖ ≤ C*X.grad x) :
    ∃ d : Representation F, Spaces d.pair Y L mesh e := by
  let U := s.vel X mesh e
  let R := s.pres Y mesh
  let V := mixedKernel F U R
  have hu : U ≤ X.dir := fun _ hv => hv.1
  have hv : V ≤ U := fun _ hv => hv.1
  letI : FiniteDimensional ℝ U := s.finite_velocity _ _ _
  letI : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le hv
  let d := gradientOn F V
  let H := LinearMap.range d
  letI : FiniteDimensional ℝ H := d.finiteDimensional_range
  let J : H ≃L[ℝ] V :=
    (LinearEquiv.ofInjective d (gradientOn_injective F (hv.trans hu) pc)).toContinuousLinearEquiv.symm
  have he (v w : V) : ⟪F.grad v,F.grad w⟫=⟪J.symm v,J.symm w⟫ := rfl
  have hf (v : W) : (∃ w : V, V.subtypeₗᵢ w=v) ↔ v ∈ U ∧ ∀ q ∈ R, ⟪q,F.div v⟫=0 := by
    constructor
    · rintro ⟨w,rfl⟩
      exact w.prop
    · intro h
      exact ⟨⟨v,h⟩,rfl⟩
  let E : Pair F J V.subtypeₗᵢ := ⟨U,R,s.finite_pressure _ _,hu,hf,he⟩
  exact ⟨⟨V,H,inferInstance,inferInstance,J,E⟩,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

end CNSAV.FEM
