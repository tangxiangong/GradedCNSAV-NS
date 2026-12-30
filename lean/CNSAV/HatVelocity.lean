import CNSAV.HatDerivative
import CNSAV.CriticalFirst
import CNSAV.CriticalFractional
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The first experimental datum, its exact support, and the resulting fixed rough datum. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}

/-- Stream of the first experiment on the physical plane. -/
noncomputable def hatStream (x : Plane) := hat (F.symm x)

/-- The inverse transpose action on the weak parameter gradient. -/
noncomputable def hatGradient (x : Plane) : Plane :=
  WithLp.toLp 2 (fun i => hatAlong (F.symm x) (F.symm (axis i)))

/-- Pullback of the weak identity by the actual slanted matrix. -/
theorem hat_physical_parts (hp : ContDiff ℝ ∞ ψ) (i : Fin 2) :
    (∫ z in box.region, ψ z*hatGradient z i)=
    -(∫ z in box.region, fderiv ℝ ψ z (axis i)*hatStream z) := by
  have hd (z : Plane) :
      fderiv ℝ (ψ ∘ F) z (F.symm (axis i))=fderiv ℝ ψ (F z) (axis i) := by
    have h : HasFDerivAt F F.toContinuousLinearMap z := F.toContinuousLinearMap.hasFDerivAt
    rw [((hp.differentiable (by simp) _).hasFDerivAt.comp z h).fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,F.apply_symm_apply]
  have hc : ContDiff ℝ ∞ F := F.toContinuousLinearMap.contDiff
  have h := hat_direction (hp.comp hc) (F.symm (axis i))
  simp only [Function.comp_apply,hd] at h
  rw [box_integral,box_integral]
  have he (x : Plane) : hatGradient (F x) i=hatAlong x (F.symm (axis i)) := by
    change hatAlong (F.symm (F x)) _=_
    rw [F.symm_apply_apply]
  simp only [he,hatStream,F.symm_apply_apply,h,mul_neg]

/-- Existence of the exact weak curl in the physical mass space. -/
theorem hat_exists : ∃ v : Velocity box, StreamDatum box.region hatStream (turn hatGradient) v := by
  apply local_stream box.isOpen.measurableSet Subset.rfl
    (compact_mass box_compact (hat_continuous.comp F.symm.continuous)) _ (fun _ => hat_physical_parts)
  have h (i : Fin 2) :
      MemLp (fun z => hatRow i (F.symm z)) 2 (volume.restrict box.region) := by
    simpa only [one_mul] using row_mem box_compact F.symm.continuous
      (continuous_const (y := (1:ℝ))) i
  apply memLp_piLp_iff.mpr
  intro i
  exact ((h 0).const_mul (F.symm (axis i) 0)).add ((h 1).const_mul (F.symm (axis i) 1))

/-- First prescribed velocity. -/
noncomputable def hatVelocity := hat_exists.choose

/-- Second prescribed velocity, including every scale in one fixed L² datum. -/
noncomputable def roughVelocity := critical hatVelocity

/-- The background is absent at every depth from the third triangle onward. -/
theorem hat_tail : TailZero hatVelocity := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  filter_upwards [ae_restrict_of_ae hat_exists.choose_spec.velocity,
    ae_restrict_mem (show MeasurableSet (patchSet n) from isOpen_interior.measurableSet)]
    with x he hx
  change rep hatVelocity x=(box.region.indicator (turn hatGradient)) x at he
  rw [he,indicator_of_mem (patch_inside n hx)]
  obtain ⟨z,rfl⟩ := F.surjective x
  obtain ⟨h₁,_,h₂⟩ := (patch_mem n z).mp hx
  have hh : z 1 ≤ vertical.a := by
    have h₃ : pitch n ≤ 2/8 := (pitch_anti hn).trans_eq (by norm_num [pitch])
    linarith only [show vertical.a=2/8 from rfl,h₂,h₃,(pitch_pos _).trans h₁]
  have hv := vertical.lower hh
  ext i
  fin_cases i <;> simp [turn,hatGradient,hatAlong,hatRow,knots,hv.1,hv.2]

/-- Both physical data meet the hypotheses of the main theorem.
The second admits neither positive fractional order nor a weak L²
gradient, so it also cannot have higher-order Sobolev regularity. -/
theorem experimental_data :
    hatVelocity ∈ free box ∧ roughVelocity ∈ free box ∧ roughVelocity ∉ first box ∧
      ∀ r : ℝ, 0 < r → roughVelocity ∉ (fractionalClass Plane (area box) r).space :=
  ⟨hat_exists.choose_spec.free,critical_free hat_exists.choose_spec.free,
    no_first hat_tail,fun _ hr => no_fractional hat_tail hr⟩

end CNSAV.Experiment
