import CNSAV.DualPath
import CNSAV.WeakTime

/-! Bochner derivatives in the physical dual space characterized by testing every spatial vector and every smooth interior scalar test. -/

namespace CNSAV.Domain
open Spatial MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace ENNReal Topology

namespace Energy
variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T t s δ : ℝ} {n : ℕ}
variable {J : V →L[ℝ] H} {f g : ℝ → H} {v w : ℝ → V}
    {d e : ℝ → V →L[ℝ] ℝ}

/-- Time derivative in the distributional sense. Every fixed test in
the energy space is paired in mass on the left and in duality on the right. -/
def Derivative (J : V →L[ℝ] H) (T : ℝ) (f : ℝ → H) (d : ℝ → V →L[ℝ] ℝ) :=
  ∀ v : V, ∀ φ, Temporal.Test T φ →
    (∫ s in Ioc 0 T, deriv φ s*⟪f s,J v⟫)= -(∫ s in Ioc 0 T, φ s*d s v)

/-- On a compact time interval, the distributional derivative in
the dual determines the primitive at every time and conversely. -/
theorem primitive_iff (hc : ContinuousOn f (Icc 0 T))
    (hd : MemLp d 2 (volume.restrict (Ioc 0 T))) :
    (∀ t ∈ Icc 0 T, pivot J (f t)=pivot J (f 0)+∫ s in Ioc 0 t, d s) ↔
      Derivative J T f d := by
  rcases lt_or_ge 0 T with ht|ht
  · have hi : IntegrableOn d (Ioc 0 T) := hd.integrable (by norm_num)
    have he (v : V) := Temporal.derivative_iff (f := fun t => ⟪f t,J v⟫)
      (d := fun t => d t v) ht (hc.inner continuousOn_const)
      ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hi)
    have h' (v : V) (t : ℝ) (hu : t ∈ Icc 0 T) :
        (∫ s in Ioc 0 t, d s v)=(∫ s in Ioc 0 t, d s) v :=
      (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm
        (hi.mono_set (Ioc_subset_Ioc_right hu.2))
    constructor
    · intro h v
      apply (he v).mp
      intro t hu
      dsimp only
      rw [h' v t hu,← pivot_apply,← pivot_apply,h t hu,ContinuousLinearMap.add_apply]
    · intro h t hu
      apply ContinuousLinearMap.ext
      intro v
      have hj := (he v).mpr (h v) t hu
      rw [h' v t hu] at hj
      rw [ContinuousLinearMap.add_apply,pivot_apply,pivot_apply]
      exact hj
  · constructor
    · intro _ v φ _
      simp [Ioc_eq_empty_of_le ht]
    · intro _ t hu
      have he := hu.1.antisymm (hu.2.trans ht)
      subst t
      simp


/-- A trajectory with a square-integrable distributional derivative.
The mass representative is continuous and agrees almost everywhere
with the state in the test space. -/
structure TestedPath (J : V →L[ℝ] H) (T : ℝ) (f : ℝ → H) (w : ℝ → V)
    (D : ℝ → V →L[ℝ] ℝ) : Prop where
  /-- Continuous mass trace on the closed interval. -/
  continuous : ContinuousOn f (Icc 0 T)
  /-- The test-space representative is square integrable. -/
  state : MemLp w 2 (volume.restrict (Ioc 0 T))
  /-- The two velocities coincide in the mass space almost everywhere. -/
  represents : ∀ᵐ t ∂volume.restrict (Ioc 0 T), J (w t)=f t
  /-- The dual-valued function is square integrable. -/
  derivative : MemLp D 2 (volume.restrict (Ioc 0 T))
  /-- Distributional time derivative against smooth interior tests. -/
  tested : Derivative J T f D

/-- The two regularity descriptions coincide for the prescribed mass
range. The identification uses only Bochner integrability. -/
theorem path_iff : Path J T f v d ↔
    (∀ t ∈ Icc 0 T, f t ∈ closure (Set.range J)) ∧ TestedPath J T f v d := by
  constructor
  · intro p
    exact ⟨p.constraint,p.continuous,p.state,p.represents,p.derivative,
      (primitive_iff p.continuous p.derivative).mp p.primitive⟩
  · rintro ⟨hr,p⟩
    exact ⟨p.continuous,hr,p.state,p.represents,p.derivative,
      (primitive_iff p.continuous p.derivative).mpr p.tested⟩

end Energy

end CNSAV.Domain
