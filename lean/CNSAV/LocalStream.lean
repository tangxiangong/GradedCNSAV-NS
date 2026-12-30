import CNSAV.ProjectionPoisson
import CNSAV.MassPairing

/-! Local stream certificates in the actual Dirichlet and solenoidal mass spaces. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {U : Set Plane} {f g : Plane → Plane} {u v : Velocity Ω}

/-- The clockwise rotation used for both numerical initial velocities. -/
noncomputable def turn (g : Plane → Plane) (x : Plane) : Plane := !₂[g x 1,-g x 0]

/-- Local scalar stream, extended by zero, and its clockwise curl. -/
structure StreamDatum (U : Set Plane) (φ : Plane → ℝ) (f : Plane → Plane)
    (v : Velocity Ω) : Prop where
  /-- Representative of the velocity on the full plane. -/
  velocity : rep v =ᵐ[volume] U.indicator f
  /-- Distributional stream, with no boundary trace defect. -/
  stream : ∃ q ∈ scalarFirst Ω true, rep q =ᵐ[volume] U.indicator φ ∧
    v= -rotation Ω (gradQ Ω q)

/-- Solenoidal initial data, including the normal boundary condition. -/
theorem StreamDatum.free (a : StreamDatum U φ f v) : v ∈ Domain.free Ω := by
  obtain ⟨q,hq,_,he⟩ := a.stream
  rw [he]
  exact (Domain.free Ω).neg_mem (rotated_free (trace_density Ω) hq)

/-- Pairing with any mass field requires integration only over the patch. -/
theorem StreamDatum.pair (a : StreamDatum U φ f v) (ho : MeasurableSet U) (u : Velocity Ω) :
    ⟪v,u⟫=∫ z in U, ⟪f z,rep u z⟫ := by
  rw [rep_pair,← integral_indicator ho]
  apply integral_congr_ae
  filter_upwards [a.velocity] with z hz
  by_cases h : z ∈ U <;> simp [hz,h]

/-- Mass square from the actual representative on the patch. -/
theorem StreamDatum.square (a : StreamDatum U φ f v) (ho : MeasurableSet U) :
    ‖v‖^2=∫ z in U, ‖f z‖^2 := by
  rw [← real_inner_self_eq_norm_sq,a.pair ho]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae a.velocity,ae_restrict_mem ho] with z hz h
  rw [hz,indicator_of_mem h,real_inner_self_eq_norm_sq]

/-- Realize a local L² function in the physical mass space, with
a prescribed zero extension to the whole plane. -/
theorem patch_mass {E : Type*} [NormedAddCommGroup E] {g : Plane → E}
    (ho : MeasurableSet U) (hu : U ⊆ Ω.region)
    (hm : MemLp g 2 (volume.restrict U)) :
    ∃ v : Mass Ω E, rep v =ᵐ[volume] U.indicator g := by
  have h := ((memLp_indicator_iff_restrict ho).mpr hm).restrict Ω.region
  refine ⟨h.toLp _,?_⟩
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp h.coeFn_toLp] with z hz
  by_cases hr : z ∈ Ω.region
  · exact (indicator_of_mem hr _).trans (hz hr)
  · rw [rep,indicator_of_notMem hr,indicator_of_notMem (mt (@hu z) hr)]

/-- The patchwise integration-by-parts formula has exactly the
meaning of an H¹₀ stream and an L² solenoidal curl on the polygon. -/
theorem local_stream (ho : MeasurableSet U) (hu : U ⊆ Ω.region)
    (hm : MemLp φ 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hd : ∀ ψ, ContDiff ℝ ∞ ψ → ∀ i : Fin 2, (∫ z in U, ψ z*g z i)=
      -(∫ z in U, fderiv ℝ ψ z (axis i)*φ z)) :
    ∃ v : Velocity Ω, StreamDatum U φ (turn g) v := by
  obtain ⟨q,hq⟩ := patch_mass ho hu hm
  obtain ⟨w,hw⟩ := patch_mass ho hu hg
  have h : ScalarGrad true q w := by
    intro i ψ hψ
    have ht := hd ψ hψ.1 i
    rw [← integral_indicator ho,← integral_indicator ho] at ht
    refine Eq.trans (integral_congr_ae ?_) (ht.trans (congrArg Neg.neg (integral_congr_ae ?_)))
    · filter_upwards [coord_rep w i,hw] with z hz ht
      by_cases h : z ∈ U <;> simp [hz,ht,h]
    · filter_upwards [hq] with z hz
      by_cases h : z ∈ U <;> simp [hz,h]
  have he : gradQ Ω q=w := (scalarGradient Ω false).eval (fun j => (h j).interior)
  refine ⟨-rotation Ω w,?_,q,⟨w,h⟩,hq,by rw [he]⟩
  rw [← neg_one_smul ℝ]
  filter_upwards [rep_smul (-1) (rotation Ω w),hw,rotated_rep₀ w,rotated_rep₁ w] with z hz ht h₀ h₁
  ext i
  rw [hz]
  fin_cases i <;> by_cases h : z ∈ U <;> simp [h₀,h₁,ht,h,turn]

end CNSAV.Experiment
