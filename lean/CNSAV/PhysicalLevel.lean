import CNSAV.InitialObstruction
import CNSAV.PolygonEstimates
import CNSAV.PhysicalRates
import CNSAV.MixedKernel

/-! A single spatial discretization with its actual trial
spaces. The scalar test functionals live on the same ambient L²
space at all levels, including at the rough initial value. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
open Paper
variable {e : Element} {h : ℝ} {n : ℕ} {hs : strong Ω ≤ bounded Ω}
    {mesh : Triangulation Ω n h A} {d : Representation (forms hs)}
    {D : Velocity Ω →L[ℝ] Velocity Ω}
    {G : d.mass →L[ℝ] d.mass →L[ℝ] d.mass} {Z : Seminorm ℝ d.mass}

/-- A spatial level of the method, allowing either of the two
mixed elements and retaining the discrete pressure constraint. -/
structure Level (Ω : Polygon) (A : ℝ) (e : Element) where
  /-- Embedding used by the field realization. -/
  boundedness : strong Ω ≤ bounded Ω
  /-- Mesh diameter. -/
  size : ℝ
  /-- Number of cells. -/
  count : ℕ
  /-- Physical triangulation. -/
  triangulation : Triangulation Ω count size A
  /-- The mass and energy copy of the kernel. -/
  space : Representation (forms boundedness)
  /-- Identification with the specified polynomial pair. -/
  shapes : Spaces space.pair (pressure Ω) (coords Ω) triangulation e
  /-- The RT mass projection. -/
  flux : Velocity Ω →L[ℝ] Velocity Ω
  /-- Its constrained orthogonality and polynomial shape. -/
  rt : RTProjection (coords Ω) triangulation (helm Ω) flux
  /-- Discrete bilinear convection on the kernel. -/
  convection : space.mass →L[ℝ] space.mass →L[ℝ] space.mass
  /-- Joint seminorm used by the temporal estimates. -/
  joint : Seminorm ℝ space.mass
  /-- The bilinear load is exactly the projected RT advection. -/
  scheme : Galerkin (fields boundedness) (helm Ω) flux space.mass.subtypeₗᵢ
    space.identify convection joint

namespace Level
variable (l : Level Ω A e)

/-- The actual mass projection, for any ambient vector. -/
noncomputable def projectTo (l : Level Ω A e) := project l.space.mass.subtypeₗᵢ

/-- The scalar diffusion pairing for a test z and velocity u.
Both are projected in mass. -/
noncomputable def diffusion (l : Level Ω A e) (z u : Velocity Ω) :=
  ⟪stokesOperator l.space.identify (l.projectTo u),l.projectTo z⟫

/-- Bilinear convection pairing with a projected mass test. -/
noncomputable def trilinear (l : Level Ω A e) (z u v : Velocity Ω) :=
  ⟪l.convection (l.projectTo u) (l.projectTo v),l.projectTo z⟫

/-- The embedding is the inclusion of the computed kernel. -/
@[simp] theorem fixed (v : l.space.mass) : l.projectTo v=v := project_embed _ _

/-- Contractivity of the actual projection. -/
theorem contraction (u : Velocity Ω) : ‖l.projectTo u‖ ≤ ‖u‖ := project_mass _ _

/-- The tested projection can be removed against any kernel member. -/
theorem pair (z : Velocity Ω) (v : l.space.mass) : ⟪v,l.projectTo z⟫=⟪(v:Velocity Ω),z⟫ := by
  rw [real_inner_comm]
  exact (project_test l.space.mass.subtypeₗᵢ z v).trans (real_inner_comm _ _)

/-- The tested discrete diffusion is the physical gradient pairing. -/
theorem diffusion_pair (z u : Velocity Ω) : l.diffusion z u=
    ⟪grad Ω (l.projectTo u),grad Ω (l.projectTo z)⟫ := by
  change _=⟪(forms l.boundedness).grad (l.space.mass.subtypeₗᵢ (l.projectTo u)),
    (forms l.boundedness).grad (l.space.mass.subtypeₗᵢ (l.projectTo z))⟫
  rw [l.space.pair.test]
  exact test_stokesOperator _ _ _

/-- The mass pairing uses the true pointwise RT product. -/
theorem trilinear_pair (hd : TraceDensity Ω) (z u v : Velocity Ω) :
    l.trilinear z u v= -⟪advect Ω (l.flux (l.projectTo u)) (l.projectTo z),l.projectTo v⟫ :=
  l.scheme.reverse (advection _ (skew hd)) _ _ _

end Level

end CNSAV.Domain
