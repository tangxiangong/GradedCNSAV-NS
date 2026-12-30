import CNSAV.PhysicalSmoothing

/-! Uniform convergence of the physical initial suprema as the time window shrinks. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {ι : Type*} {pair : ι → Element} {L : ℝ} {b₀ : ℝ → ℝ}

/-- Supremum of the square-root weighted norm q over the entire
positive initial window ending at b. -/
noncomputable def initialMaximum (q : ℝ → ℝ) (b : ℝ) :=
  sSup ((fun s => Real.sqrt s*q s) '' Ioc 0 b)

private theorem initial_limit (q : ι → ℝ → ℝ)
    (hn : ∀ i s, 0 ≤ q i s) (ht : 0 < T)
    (h : ∀ δ, 0 < δ → ∃ a, 0 < a ∧ ∀ i s, s ∈ Ioc 0 T → s ≤ a → Real.sqrt s*q i s ≤ δ) :
    TendstoUniformly (fun b i => initialMaximum (q i) b) (fun _ => 0) (𝓝[>] 0) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε he
  obtain ⟨a,ha,small⟩ := h (ε/2) (half_pos he)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (lt_min ha ht)).filter_mono nhdsWithin_le_nhds] with b hb hb'
  intro i
  have hp : 0 ≤ initialMaximum (q i) b := by
    apply Real.sSup_nonneg
    rintro _ ⟨s,_,rfl⟩
    exact mul_nonneg (Real.sqrt_nonneg _) (hn i s)
  rw [dist_zero_left,Real.norm_of_nonneg hp]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply csSup_le ((nonempty_Ioc.mpr (show 0 < b from hb)).image _)
  rintro _ ⟨s,hs,rfl⟩
  exact small i s ⟨hs.1,hs.2.trans (le_trans hb'.le (min_le_right _ _))⟩
    (hs.2.trans (le_trans hb'.le (min_le_left _ _)))

/-- The norm in the initial smallness lemma for a mixed path. It
contains both physical essential suprema on the same polygon. -/
noncomputable def MixedPath.initialNorm (w : MixedPath l x) (s : ℝ) :=
  normAt 0 (w.velocity s : Velocity Ω)+normAt 0 (l.flux (w.velocity s))+
    ‖grad Ω (w.velocity s : Velocity Ω)‖

/-- The strong spatial norm of the continuous solution, weighted on
positive times only, vanishes uniformly on shrinking initial intervals. -/
theorem continuous_initial_limit (ht : 0 < T)
    (h : ∀ δ, 0 < δ → 0 < b₀ δ ∧ ∀ s ∈ Ioc 0 T, s ≤ b₀ δ →
      Real.sqrt s*(normAt 0 (f s)+‖grad Ω (f s)‖) ≤ δ) :
    Tendsto (initialMaximum (fun s => normAt 0 (f s)+‖grad Ω (f s)‖))
      (𝓝[>] 0) (𝓝 0) :=
  (initial_limit (fun _ : Unit => fun s => normAt 0 (f s)+‖grad Ω (f s)‖)
    (fun _ _ => add_nonneg (normAt_nonneg _ _) (norm_nonneg _)) ht
    (fun δ hd => ⟨b₀ δ,(h δ hd).1,fun _ => (h δ hd).2⟩)).tendsto_at ()

/-- The physical suprema converge to zero uniformly on any family
sharing a single initial modulus b₀. Elements may vary with the index.
The limit is over continuous time, without a smallest time step. -/
theorem Level.Smoothing.uniform_initial {l : ∀ i, Level Ω A (pair i)}
    (h : ∀ i, (l i).Smoothing x f T L b₀) (ht : 0 < T) (hp : ∀ δ, 0 < δ → 0 < b₀ δ)
    (w : ∀ i, MixedPath (l i) x) :
    TendstoUniformly (fun b i => initialMaximum (w i).initialNorm b)
      (fun _ => 0) (𝓝[>] 0) := by
  have eq (i : ι) (s : ℝ) : (w i).initialNorm s=(l i).joint ((w i).velocity s) :=
    ((l i).joint_eq _).symm
  apply initial_limit _ _ ht
  · intro δ hd
    refine ⟨b₀ δ,hp δ hd,?_⟩
    intro i s hs hb
    rw [eq]
    exact (((h i).initial δ hd).2 (w i) s hs hb).2.1
  · intro i s
    rw [eq]
    exact apply_nonneg _ _

end CNSAV.Domain
