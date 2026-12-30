import CNSAV.EnergyChain

/-! Bochner time regularity in the energy space and its dual, with a continuous mass trace. -/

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

/-- The inclusion into the dual of the test space, obtained from
the given embedding by the mass pairing. -/
noncomputable def pivot (J : V →L[ℝ] H) : H →L[ℝ] (V →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv.toContinuousLinearMap.comp
    J.adjoint

/-- The pivot on a test is exactly the original mass inner product. -/
theorem pivot_apply (x : H) (v : V) : pivot J x v=⟪x,J v⟫ :=
  J.adjoint_inner_left _ _

/-- The velocity and its derivative use Bochner L² on the full time
interval. The primitive identity in V' expresses the weak derivative. -/
structure Path (J : V →L[ℝ] H) (T : ℝ) (f : ℝ → H) (w : ℝ → V)
    (D : ℝ → (V →L[ℝ] ℝ)) : Prop where
  /-- The prescribed mass representative is continuous at both endpoints. -/
  continuous : ContinuousOn f (Icc 0 T)
  /-- Every mass trace belongs to the closure of the embedded tests. -/
  constraint : ∀ t ∈ Icc 0 T, f t ∈ closure (Set.range J)
  /-- Finite total Dirichlet energy. -/
  state : MemLp w 2 (volume.restrict (Ioc 0 T))
  /-- Almost everywhere the test-space representative is the given velocity. -/
  represents : ∀ᵐ t ∂volume.restrict (Ioc 0 T), J (w t)=f t
  /-- The derivative belongs to the actual continuous dual. -/
  derivative : MemLp D 2 (volume.restrict (Ioc 0 T))
  /-- Primitive of the derivative with the mass trace as integration constant. -/
  primitive : ∀ t ∈ Icc 0 T, pivot J (f t)=pivot J (f 0)+∫ s in Ioc 0 t, D s

end Energy

end CNSAV.Domain
