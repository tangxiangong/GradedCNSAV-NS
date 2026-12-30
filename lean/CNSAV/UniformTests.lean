import CNSAV.WeakLimit

/-! Uniform approximation of the weak load and the projected velocities along compact sets of solenoidal mass inputs. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
open Paper
variable {e : Element} {l : Level Ω A e} {L : ℕ → Level Ω A e}
variable {S : Set (Velocity Ω)} {ε δ R : ℝ} (p : Refinement L)
    (d : TestDense (helm Ω) (core Ω Plane))
    (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω)
    (hs : IsCompact S) (hf : S ⊆ free Ω)

include p hz hp hs in
/-- The gradient test may vary with the level uniformly over
all exact quadratic stresses from this compact set. -/
theorem Refinement.compact_test :
    TendstoUniformlyOn (fun i x => weakLoad x x ((L i).lift z))
      (fun x => weakLoad x x z) atTop S := by
  have hc : Continuous (fun x : Velocity Ω => tensorMass Ω x x) :=
    (tensorMass Ω).continuous.clm_apply continuous_id
  have ht := compact_tensor_limit (fun i => (p.estimates i).gradient _ hz hp)
    (p.weak_star hz hp) (hs.image hc)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with i hi x hx
  rw [weakLoad_tensor (core_gradient hz),weakLoad_tensor
    (z := (L i).lift z) ((p.estimates i).gradient _ hz hp).1,dist_neg_neg]
  exact hi _ (Set.mem_image_of_mem _ hx)

include p d hs hf in
/-- Moving input version of both compact mass limits. The first
estimate is for the mixed projection, the second for the RT
projection of this mixed field. -/
theorem Refinement.near_projections (he : 0 < δ) :
    ∀ᶠ i in atTop, ∀ x ∈ S, ∀ v, ‖v-x‖ ≤ δ →
      ‖(L i).lift v-x‖ ≤ 2*δ ∧ ‖(L i).flux ((L i).lift v)-x‖ ≤ 3*δ := by
  obtain ⟨h₁,h₂⟩ := p.compact_projections d hs hf
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₁ δ he,
    Metric.tendstoUniformlyOn_iff.mp h₂ δ he] with i hi hj x hx v hv
  have hu : ‖(L i).lift x-x‖ ≤ δ := by
    rw [norm_sub_rev,← dist_eq_norm]; exact (hi x hx).le
  have hu' : ‖(L i).flux x-x‖ ≤ δ := by
    rw [norm_sub_rev,← dist_eq_norm]; exact (hj x hx).le
  have h : ‖(L i).lift v-x‖ ≤ 2*δ := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ ((L i).lift x) _).trans
    rw [← map_sub,two_mul]
    exact add_le_add (((L i).lift_bound _).trans hv) hu
  refine ⟨h,?_⟩
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((L i).flux x) _).trans
  rw [← map_sub,show 3*δ=2*δ+δ by ring]
  exact add_le_add (((L i).rt.mass _).trans h) hu'

end CNSAV.Domain
