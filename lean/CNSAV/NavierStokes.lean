import CNSAV.StrongStokes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import CNSAV.Continuum

/-! The no-slip Navier–Stokes problem on the polygon. The
solution properties below are proved by a mixed Galerkin limit. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
variable {T R : ℝ} {f : ℝ → Velocity Ω}

/-- Velocity formulation of the unforced, unit-viscosity problem
with strong time derivative only at positive interior times. -/
structure Solution (x : Velocity Ω) (T : ℝ) (f : ℝ → Velocity Ω) : Prop where
  /-- Continuity up to the rough initial datum. -/
  continuous : ContinuousOn f (Icc 0 T)
  /-- Exact initial condition. -/
  initial : f 0=x
  /-- No-slip and strong velocity at positive times. -/
  regular : ∀ s ∈ Ioc 0 T, f s ∈ strong Ω
  /-- Distributional incompressibility. -/
  incompressible : ∀ s ∈ Ioc 0 T, divergence Ω (f s)=0
  /-- Equation with pressure eliminated by solenoidal testing. -/
  equation : ∀ s ∈ Ioo 0 T, ∃ y, HasDerivAt f y s ∧
    ∀ v ∈ dir Ω, divergence Ω v=0 →
      ⟪y,v⟫+⟪grad Ω (f s),grad Ω v⟫+⟪advect Ω (f s) (f s),v⟫=0

/-- Positive-time strong derivatives of every order, with uniform
Stokes regularity after multiplication by the order-dependent weight. -/
def RegularTrajectory (T : ℝ) (f : ℝ → Velocity Ω) : Prop :=
  ∀ j : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ s ∈ Ioc 0 T,
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f s) s ∧
    iteratedDeriv j f s ∈ stokesDomain Ω ∧ s^j*s*strongNorm (iteratedDeriv j f s) ≤ R

/-- A single global solution for each fixed solenoidal mass datum,
with all its positive-time estimates on any finite interval. -/
def ContinuousTheory (Ω : Polygon) :=
  ∀ x ∈ free Ω, ∃ f, ∀ T : ℝ, 0 < T → Solution x T f ∧ RegularTrajectory T f

/-- Continuous mass constraint including the natural boundary flux. -/
theorem Solution.solenoidal (a : Solution x T f) (hd : TraceDensity Ω)
    {s : ℝ} (hs : s ∈ Ioc 0 T) : f s ∈ free Ω :=
  dir_free hd (a.regular s hs).1 (a.incompressible s hs)

/-- The variational equation implies the differential equation
in the bounded-inverse formulation by uniqueness of stationary
velocities. -/
theorem Solution.motion (a : Solution x T f) (hs : strong Ω ≤ bounded Ω)
    (hd : TraceDensity Ω) (pc : Poincare Ω A) (sol : ∀ x, Stokes x (K x))
    (hx : x ∈ free Ω) : Motion K (helm Ω) x T f (continuousLoad (fields hs) f) := by
  refine ⟨a.continuous,a.initial.trans (helm_fixed.mpr hx).symm,
    fun _ ht => helm_fixed.mpr (a.solenoidal hd ht),?_⟩
  intro s h
  obtain ⟨y,hy,he⟩ := a.equation s h
  have ht := Ioo_subset_Ioc_self h
  refine ⟨y,hy,(sol _).unique ⟨(dir Ω).neg_mem (a.regular s ht).1,
    (free Ω).neg_mem (a.solenoidal hd ht),?_⟩ pc⟩
  intro v hv hp
  change ⟪grad Ω (-f s),grad Ω v⟫=⟪y+advect Ω (f s) (f s),v⟫
  rw [map_neg,inner_neg_left,inner_add_left]
  linarith only [he v hv (free_div hv hp)]

/-- Extract the order-zero estimate and the inverse formulation for
the spatial comparison, retaining all higher derivatives. -/
theorem ContinuousTheory.exact (a : ContinuousTheory Ω) (hs : strong Ω ≤ bounded Ω)
    (hd : TraceDensity Ω) (pc : Poincare Ω A) (sol : ∀ x, Stokes x (K x))
    (hx : x ∈ free Ω) (ht : 0 < T) :
    ∃ f, Solution x T f ∧ RegularTrajectory T f ∧
      ∃ R : ℝ, 0 < R ∧ Exact (fields hs) K (helm Ω) x T R f := by
  obtain ⟨f,h⟩ := a x hx
  obtain ⟨hf,hg⟩ := h T ht
  obtain ⟨R,hr,hi⟩ := hg 0
  refine ⟨f,hf,hg,R,hr,ht,helm_fixed.mpr hx,hf.motion hs hd pc sol hx,
    fun s h' => ⟨hf.regular s h',?_⟩⟩
  simpa using (hi s h').2.2

end CNSAV.Domain
