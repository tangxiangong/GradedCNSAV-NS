import CNSAV.VariationalStokes

/-! The inverse Stokes operator in the physical mass space.
The pressure normalization and weak integration by parts identify
the kernel on arbitrary forces. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}

/-- Compact scalar tests in each Cartesian direction separate
the mass classes even when no trace is imposed on the unknown. -/
theorem dir_separate (h : ∀ w ∈ dir Ω, ⟪x,w⟫=0) : x=0 := by
  apply coord_ext
  intro i
  rw [map_zero]
  apply scalar_separate
  intro φ hφ
  have hf : Test Ω (fun z => φ z • axis i) :=
    hφ.transfer (hφ.smooth.smul contDiff_const) (by intro z hz; simp [hz])
  rw [hφ.pair,← h _ hf.dir,real_inner_comm,rep_pair]
  apply integral_congr_ae
  filter_upwards [coord_rep x i,hf.representative] with z hz ht
  simp [ht,hz,real_inner_smul_left,axis,EuclideanSpace.inner_single_left]

/-- A mixed solution with zero velocity has a pure gradient load. -/
theorem zero_velocity (hd : TraceDensity Ω) (hq : q ∈ scalarFirst Ω false)
    (h : ∀ v ∈ dir Ω, (0:ℝ)=⟪x,v⟫+⟪q,divergence Ω v⟫) : helm Ω x=0 := by
  have he : x=gradQ Ω q := by
    apply sub_eq_zero.mp
    apply dir_separate
    intro w hw
    rw [inner_sub_left,pressure_parts hd hq hw,sub_neg_eq_add,← h _ hw]
  rw [he,helm_gradient hq]

variable (sol : ∀ x, Stokes x (K x))
include sol

/-- Reciprocity of stationary velocities follows by cross testing. -/
theorem stokes_symmetry (x y : Velocity Ω) : ⟪K x,y⟫=⟪x,K y⟫ := by
  rw [real_inner_comm,← (sol y).test _ (sol x).boundary (sol x).constraint,
    real_inner_comm,(sol x).test _ (sol y).boundary (sol y).constraint]

/-- The load may be projected because the variational tests have
vanishing weak divergence and normal flux. -/
theorem stokes_restrict (pc : Poincare Ω A) (x : Velocity Ω) : K (helm Ω x)=K x := by
  apply (sol _).unique _ pc
  refine ⟨(sol x).boundary,(sol x).constraint,?_⟩
  intro v hv hp
  rw [(sol x).test _ hv hp,helm_symmetric,helm_fixed.mpr hp]

variable (pc : Poincare Ω A) (reg : StokesRegularity Ω A) (hd : TraceDensity Ω)
include pc reg hd

/-- Reinsert the mixed pressure for the velocity selected by the
inverse and retain the full estimate on the pair. -/
theorem stokes_mixed (x : Velocity Ω) :
    K x ∈ strong Ω ∧ ∃ p ∈ (pressure Ω).space,
      (∀ v ∈ dir Ω, ⟪grad Ω (K x),grad Ω v⟫=⟪x,v⟫+⟪p,divergence Ω v⟫) ∧
      strongNorm (K x)+(pressure Ω).cost p ≤ A*‖x‖ := by
  obtain ⟨z,hz,he⟩ := reg.solve hd x
  rwa [(sol x).unique hz pc]

/-- All stationary hypotheses in the finite element analysis,
including the kernel condition needed by the heat comparison. -/
theorem elliptic (hs : strong Ω ≤ bounded Ω) (ha : 1 ≤ A) :
    Elliptic (forms hs) (pressure Ω) K A := by
  have hm := stokes_mixed sol pc reg hd
  refine ⟨⟨helm_symmetric,helm_idem,stokes_symmetry sol,?_,stokes_restrict sol pc,?_⟩,
    ha,fun x => (hm x).1,fun x => (hm x).2⟩
  · intro x
    rw [real_inner_comm,← (sol x).test _ (sol x).boundary (sol x).constraint]
    exact real_inner_self_nonneg
  · intro x hx
    obtain ⟨q,hq,ht,_⟩ := (hm x).2
    apply zero_velocity hd hq.1
    simpa only [hx,map_zero,inner_zero_left] using ht

end CNSAV.Domain
