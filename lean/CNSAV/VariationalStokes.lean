import CNSAV.StrongGreen
import CNSAV.SkewAdvection

/-! The quantitative stationary Stokes estimate and its inverse.
StationaryRegularity derives the estimate from qualitative velocity regularity. The source force is an arbitrary square-integrable field
and is never identified with a continuously solenoidal field. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}

/-- Boundary Poincaré inequality on the original domain. -/
def Poincare (Ω : Polygon) (A : ℝ) := ∀ v ∈ dir Ω, ‖v‖ ≤ A*‖grad Ω v‖

/-- Variational Stokes equation after testing with continuous
solenoidal velocities. The load need not be solenoidal. -/
structure Stokes (x z : Velocity Ω) : Prop where
  /-- No-slip velocity. -/
  boundary : z ∈ dir Ω
  /-- Continuous weak divergence and zero normal flux. -/
  constraint : z ∈ free Ω
  /-- Equation on the constrained test space. -/
  test : ∀ v ∈ dir Ω, v ∈ free Ω → ⟪grad Ω z,grad Ω v⟫=⟪x,v⟫

/-- Stationary mixed solvability and polygon regularity, with the
norm of both unknowns. The unit-viscosity estimate follows in
Stationary.VelocityShift.regularity from the velocity shift alone. -/
def StokesRegularity (Ω : Polygon) (A : ℝ) :=
  ∀ x : Velocity Ω, ∃ z ∈ strong Ω, ∃ p ∈ (pressure Ω).space,
    divergence Ω z=0 ∧
    (∀ v ∈ dir Ω, ⟪grad Ω z,grad Ω v⟫=⟪x,v⟫+⟪p,divergence Ω v⟫) ∧
    strongNorm z+(pressure Ω).cost p ≤ A*‖x‖

/-- Velocities of variational solutions are unique by Poincaré.
Neither a pressure estimate nor a pressure uniqueness hypothesis is used. -/
theorem Stokes.unique (a : Stokes x u) (b : Stokes x v) (pc : Poincare Ω A) : u=v := by
  have hd := (dir Ω).sub_mem a.boundary b.boundary
  have hs := (free Ω).sub_mem a.constraint b.constraint
  have hh : ⟪grad Ω (u-v),grad Ω (u-v)⟫=0 := by
    nth_rw 1 [map_sub]
    rw [inner_sub_left,a.test _ hd hs,b.test _ hd hs,sub_self]
  have h := pc _ hd
  rw [inner_self_eq_zero.mp hh,norm_zero,mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Linear combinations of the variational equations. -/
theorem Stokes.combine (a : Stokes x u) (b : Stokes y v) (c : ℝ) :
    Stokes (x+c • y) (u+c • v) := by
  refine ⟨(dir Ω).add_mem a.boundary ((dir Ω).smul_mem c b.boundary),
    (free Ω).add_mem a.constraint ((free Ω).smul_mem c b.constraint),?_⟩
  intro w hw hp
  rw [map_add,map_smul,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,a.test _ hw hp,b.test _ hw hp]

/-- The inverse is defined on all mass fields by variational solution. -/
theorem stokes_graph (pc : Poincare Ω A) :
    Graph (Stokes (Ω := Ω)) :=
  ⟨⟨(dir Ω).zero_mem,(free Ω).zero_mem,by simp⟩,fun _ _ _ _ a b => a.combine b,
    fun _ _ _ a b => a.unique b pc⟩

variable (pc : Poincare Ω A) (reg : StokesRegularity Ω A) (hd : TraceDensity Ω)
include reg hd

/-- Eliminate the pressure by testing the mixed solution in the
continuous kernel. -/
theorem StokesRegularity.solve (x : Velocity Ω) :
    ∃ z, Stokes x z ∧ z ∈ strong Ω ∧ ∃ p ∈ (pressure Ω).space,
      (∀ v ∈ dir Ω, ⟪grad Ω z,grad Ω v⟫=⟪x,v⟫+⟪p,divergence Ω v⟫) ∧
      strongNorm z+(pressure Ω).cost p ≤ A*‖x‖ := by
  obtain ⟨z,hz,p,hp,hs,ht,he⟩ := reg x
  refine ⟨z,⟨hz.1,dir_free hd hz.1 hs,?_⟩,hz,p,hp,ht,he⟩
  intro v hv hv'
  rw [ht _ hv,free_div hv hv',inner_zero_right,add_zero]

include pc

/-- A bounded inverse in the mass space from the mixed estimate,
without invoking a discrete approximation or semigroup bound. -/
theorem StokesRegularity.operator :
    ∃ K : Velocity Ω →L[ℝ] Velocity Ω, ∀ x, Stokes x (K x) := by
  let L := (stokes_graph pc).map
  have h (x : Velocity Ω) : Stokes x (L x) ∧ ‖L x‖ ≤ A*‖x‖ := by
    obtain ⟨z,hz,_,p,_,_,he⟩ := reg.solve hd x
    rw [show L x=z from (stokes_graph pc).eval hz]
    exact ⟨hz,(strong_lower _).trans ((le_add_of_nonneg_right ((pressure Ω).nonneg p)).trans he)⟩
  exact ⟨L.mkContinuous A (fun x => (h x).2),fun x => (h x).1⟩

end CNSAV.Domain
