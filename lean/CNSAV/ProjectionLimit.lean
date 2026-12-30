import CNSAV.UniformOperators

/-! Strong mass convergence of both projections on rough solenoidal data and uniform convergence on compact sets. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
open Paper
variable {e : Element} {l : Level Ω A e} {L : ℕ → Level Ω A e}

/-- The solenoidal core is dense in the full weakly solenoidal
mass space. Neither input at time zero needs a gradient. -/
theorem closure_free (d : TestDense (helm Ω) (core Ω Plane)) (hx : x ∈ free Ω) :
    x ∈ closure {y | y ∈ core Ω Plane ∧ y ∈ free Ω} := by
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨v,hv,hf,h⟩ := d _ (helm_fixed.mpr hx) _ (half_pos he)
  exact ⟨v,⟨hv,helm_fixed.mp hf⟩,by rw [dist_eq_norm]; exact h.trans_lt (half_lt_self he)⟩

/-- Both orthogonal projectors are contractive on the full mass space. -/
theorem Level.contractions (l : Level Ω A e) : ‖l.lift‖ ≤ 1 ∧ ‖l.flux‖ ≤ 1 :=
  ⟨l.lift.opNorm_le_bound zero_le_one (fun x => by simpa using l.lift_bound x),
    l.flux.opNorm_le_bound zero_le_one (fun x => by simpa using l.rt.mass x)⟩

variable (p : Refinement L) (d : TestDense (helm Ω) (core Ω Plane))
include p d

/-- Convergence of the mixed orthogonal projection on one fixed
solenoidal mass vector. -/
theorem Refinement.mass_limit (hx : x ∈ free Ω) :
    Tendsto (fun i => (L i).lift x) atTop (𝓝 x) :=
  closed_convergence (B := ContinuousLinearMap.id ℝ (Velocity Ω))
    (fun i => (L i).contractions.1)
    (fun _ h => (p.project (core_strong Ω h.1) h.2).1) (closure_free d hx)

/-- The separate RT convergence follows by extending the strong
field estimate using the ambient contraction. -/
theorem Refinement.rt_limit (hx : x ∈ free Ω) :
    Tendsto (fun i => (L i).flux x) atTop (𝓝 x) := by
  refine closed_convergence (B := ContinuousLinearMap.id ℝ (Velocity Ω))
    (fun i => (L i).contractions.2) ?_ (closure_free d hx)
  intro y hy
  have ht := ((p.small.pow 2).const_mul A).mul_const (strongNorm y)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) (fun n => by
      rw [norm_sub_rev]; exact (p.estimates n).rt y (core_strong Ω hy.1) hy.2)

/-- Strong convergence of the exact double projection appearing
in the first unpredicted convection load. -/
theorem Refinement.advecting_limit (hx : x ∈ free Ω) :
    Tendsto (fun i => (L i).flux ((L i).lift x)) atTop (𝓝 x) :=
  varying_test (fun i => (L i).contractions.2) (p.rt_limit d hx) (p.mass_limit d hx)

/-- The compact-subset argument applies to either projection.
In particular it applies to the continuous trajectory on any
compact time interval. -/
theorem Refinement.compact_projections {S : Set (Velocity Ω)} (hs : IsCompact S)
    (hf : S ⊆ free Ω) :
    TendstoUniformlyOn (fun i x => (L i).lift x) id atTop S ∧
    TendstoUniformlyOn (fun i x => (L i).flux x) id atTop S :=
  ⟨compact_convergence (fun i => (L i).contractions.1) hs id
    (fun _ h => p.mass_limit d (hf h)),
    compact_convergence (fun i => (L i).contractions.2) hs id
    (fun _ h => p.rt_limit d (hf h))⟩

end CNSAV.Domain
