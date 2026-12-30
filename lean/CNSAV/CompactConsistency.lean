import CNSAV.UniformTests

/-! Simultaneous consistency of both tested terms near a compact subset of solenoidal velocities. -/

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

private theorem perturbation_radius (K M D : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 3*δ ≤ ε ∧ δ*D ≤ ε/2 ∧
      3*δ*K*(2*δ+M)+M*K*(2*δ) ≤ ε/2 := by
  have ht : ∀ᶠ r : ℝ in 𝓝 0, 3*r < ε := by
    exact (continuousAt_const.mul continuousAt_id).eventually
      (gt_mem_nhds (by simpa using he : (3:ℝ)*0 < ε))
  have hd : ∀ᶠ r : ℝ in 𝓝 0, r*D < ε/2 := by
    exact (continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa using half_pos he : (0:ℝ)*D < ε/2))
  have hc : Continuous (fun r : ℝ => 3*r*K*(2*r+M)+M*K*(2*r)) := by fun_prop
  have h : ∀ᶠ r : ℝ in 𝓝 0, 3*r*K*(2*r+M)+M*K*(2*r) < ε/2 :=
    (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using half_pos he))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := (hpos.and
    ((ht.and (hd.and h)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  exact ⟨r,hr,h₁.le,h₂.le,h₃.le⟩

include p d hz hp hs hf

/-- Every sufficiently close pair of inputs works on the same
tail of meshes. The first input is the average, the second the
extrapolation. Only the exact reference belongs to the compact set. -/
theorem Refinement.compact_consistency (hd : TraceDensity Ω) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ x ∈ S, ∀ v w, ‖v-x‖ ≤ δ → ‖w-x‖ ≤ δ →
      |(L i).diffusion z v-⟪-laplace Ω z,x⟫| ≤ ε ∧
      ‖(L i).flux ((L i).lift w)-x‖ ≤ ε ∧
      |(L i).trilinear z w w-weakLoad x x z| ≤ ε := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn (continuousOn_id (s := S))
  obtain ⟨δ,hδ,h₁,h₂,h₃⟩ := perturbation_radius (testCost A z) M
    (imageCost A*strongNorm z) he
  refine ⟨δ,hδ,?_⟩
  have hx := p.compact_diffusion d hd (core_strong Ω hz) hp hs hf
  filter_upwards [p.near_projections d hs hf hδ,
    Metric.tendstoUniformlyOn_iff.mp hx _ (half_pos he),
    Metric.tendstoUniformlyOn_iff.mp (p.compact_test hz hp hs) _ (half_pos he)] with
    i hi hD hQ x hx v w hv hw
  obtain ⟨hm,ha⟩ := hi x hx w hw
  have h₄ := hD x hx
  have h₅ := hQ x hx
  rw [dist_comm,Real.dist_eq] at h₄ h₅
  have hb := p.estimates i
  refine ⟨?_,ha.trans h₁,?_⟩
  · apply (abs_sub_le _ ((L i).diffusion z x) _).trans
    have hu := hb.image z (core_strong Ω hz) hp
    have h := (hb.linear (core_strong Ω hz) hp v x).trans
      ((mul_le_mul_of_nonneg_right hv ((norm_nonneg _).trans hu)).trans h₂)
    exact (add_le_add h h₄.le).trans_eq (add_halves ε)
  · rw [hb.transport hd hz hp]
    apply (abs_sub_le _ (weakLoad x x ((L i).lift z)) _).trans
    obtain ⟨hg,ht⟩ := hb.gradient z hz hp
    have ht' := (normAt_nonneg _ _).trans ht
    have ht'' : normAt 0 (grad Ω ((L i).lift z)) ≤ testCost A z := ht
    have hn : ‖x‖ ≤ M := hM x hx
    have hu := (norm_le_norm_sub_add ((L i).lift w) x).trans (add_le_add hm hn)
    have h : ‖(L i).flux ((L i).lift w)-x‖*normAt 0 (grad Ω ((L i).lift z))*‖(L i).lift w‖+
        ‖x‖*normAt 0 (grad Ω ((L i).lift z))*‖(L i).lift w-x‖ ≤ ε/2 := by
      have hM' := (norm_nonneg _).trans hn
      apply le_trans _ h₃
      have ht₀ := normAt_nonneg 0 (grad Ω ((L i).lift z))
      gcongr
    exact (add_le_add ((weakLoad_difference (z := (L i).lift z) hg _ _ _ _).trans h)
      h₅.le).trans_eq (add_halves ε)

end CNSAV.Domain
