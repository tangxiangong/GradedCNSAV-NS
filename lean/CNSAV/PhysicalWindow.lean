import CNSAV.PrefixWindow
import CNSAV.PredictedRun
import CNSAV.PhysicalSmoothing
import CNSAV.PhysicalProjection

/-! Initial numerical regularity and smallness of the physical convection
coefficient. The order and accuracy are selected before either mesh. -/

namespace CNSAV.Domain
open FEM Spatial Paper Paper.Partition Scale Set

variable {Ω : Polygon} {A β M T α d : ℝ}
    {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}

/-- Estimates on every positive prefix ending by b for the numerical
solution at order 1+r. The maximum includes both Euler endpoints when
present. The history starts on interval two and the load coefficient
on interval three. The last three estimates give uniform initial
smallness, including each Euler endpoint. Index n denotes the interval ending at node n+1. -/
def Level.LocalPrefix {e : Element} (l : Level Ω A e) (x : Velocity Ω)
    (T α G d r ε b C : ℝ) : Prop :=
  ∀ (g : Schedule T α G) (z : PredictedRun l g x d) (j : ℕ) (lo : 1 ≤ j),
    j ≤ g.N+2 → g.t j ≤ b →
    ((Finset.range j).sup' ⟨0,Finset.mem_range.mpr lo⟩ (fun n =>
      highEnergy (fractional l.space.identify 1 r) (1+r) (cutoff g.N g.t d) g.t z.U (n+1)))+
      (∑ n ∈ Finset.range j, k g.t (n+1)*‖grad Ω (z.U (n+1) : Velocity Ω)‖^2) ≤ C ∧
    (∀ n, 1 ≤ n → n < j →
      let Y := history g.t z.U n
      Real.sqrt (g.t (n+1))*(normAt 0 (Y : Velocity Ω)+normAt 0 (l.flux Y)+
        ‖grad Ω (Y : Velocity Ω)‖) ≤ ε) ∧
    (∀ (w : MixedPath l x) (n : ℕ), 2 ≤ n → n < j →
      let Y := history g.t z.U n
      let V := meanAt g.t w.velocity n
      Real.sqrt (g.t (n+1))*(normAt 0 (l.flux Y)+normAt 0 (V : Velocity Ω)) ≤ ε ∧
      Real.sqrt (g.t (n+1))*(l.joint Y+l.joint V) ≤ ε) ∧
    (∀ i, 1 ≤ i → i ≤ j →
      highEnergy (fractional l.space.identify 1 r) (1+r) (cutoff g.N g.t d) g.t z.U i ≤ ε) ∧
    ‖z.U j-l.projectTo x‖ ≤ ε ∧
    (∑ n ∈ Finset.range j, (g.t (n+1)-g.t n)*
      ‖grad Ω (↑(stageValue (cutoff g.N g.t d) g.t z.U (n+1)) : Velocity Ω)‖^2) ≤ ε

private theorem coefficient_le {e : Element} (l : Level Ω A e) (Y V : l.space.mass) :
    normAt 0 (l.flux Y)+normAt 0 (V : Velocity Ω) ≤ l.joint Y+l.joint V := by
  rw [l.joint_eq,l.joint_eq]
  exact add_le_add
    ((le_add_of_nonneg_left (normAt_nonneg _ _)).trans (le_add_of_nonneg_right (norm_nonneg _)))
    ((le_add_of_nonneg_right (normAt_nonneg _ _)).trans (le_add_of_nonneg_right (norm_nonneg _)))

/-- For fixed solenoidal data, grading and switch, select one energy
bound per fractional order and one initial time per order and positive
accuracy. These choices work on both mixed pairs, all admissible
triangulations and graded schedules, without a maximum step restriction.
The coefficient uses the actual RT history and the mixed velocity mean. -/
theorem common_prefix (lit : ClassicalResults Ω) (B : Radii Ω) (one : 1 ≤ A)
    (hb : 0 < β) (hm : PolynomialConstant M) (hs : strong Ω ≤ bounded Ω)
    (sol : ∀ x, Stokes x (K x)) (hx : x ∈ free Ω) (hd : 0 < d) (hdT : d < T)
    (lo : (3:ℝ)/4 < α) (hi : α < 1) (G : ℝ) :
    ∃ (win : Ioo (0:ℝ) (1/2) → ℝ → ℝ) (cap : Ioo (0:ℝ) (1/2) → ℝ),
      (∀ r, 0 < cap r ∧ ∀ ε, 0 < ε → win r ε ∈ Ioo 0 (d/2)) ∧
      ∀ (e : Element) (l : Level Ω A e), InfSup l.triangulation e β →
        ∀ (r : Ioo (0:ℝ) (1/2)) (ε : ℝ), 0 < ε →
          l.LocalPrefix x T α G d r ε (win r ε) (cap r) := by
  choose C a using fun r : Ioo (0:ℝ) (1/2) => Literature.estimates lit one r r.property
  choose H u using fun r => family_bounds B A (C r) M hb
  let m := fun r : Ioo (0:ℝ) (1/2) =>
    FEM.modulus (fields hs) (helm Ω) (core Ω Plane) (H r) r B.b x
  choose win cap bound eq using fun r : Ioo (0:ℝ) (1/2) =>
    common_window (hd.trans hdT) lo hi G hd (meshCost_one r (H r) B.b)
      (sq_nonneg ‖x‖) (show 1 < 1+(r:ℝ) by linarith [r.property.1]) (m r)
  refine ⟨win,cap,bound,?_⟩
  intro e l inf r ε hε
  have analysis := (a r).at_order (u r) r.property hb sol hm inf
  have p := (a r).polygon (u r) r.property l.boundedness
  have sp := analysis.mesh.fractional p l.scheme analysis.pressure
  have gr := green l.boundedness (trace_density Ω) ((a r).one.trans (u r).lower)
  have app := analysis.mesh.approximable p l.scheme analysis.pressure analysis.tests gr
    (helm_fixed.mpr hx)
  have init := projected_budget l.space.mass.subtypeₗᵢ x
  intro g z j hj hj' ht
  obtain ⟨hwin,hcap⟩ := eq r g.grid
  rw [hwin] at ht
  have est (w : MixedPath l x) := (g.grid.enlarge (le_max_left G 2)).prefix_estimates
    hd hε (m r) sp init app w.flow z.equations j hj hj' ht
  obtain ⟨w⟩ := l.mixed_path x
  obtain ⟨high,mass,stage⟩ := (est w).2.2.2
  refine ⟨?_,?_,?_,high,mass,?_⟩
  · simp only [l.gradient,hcap]
    exact (est w).1
  · intro n hn hn' Y
    rw [← l.joint_eq Y]
    exact (est w).2.1 n hn hn'
  · intro v n hn hn'
    have h := (est v).2.2.1 n hn hn'
    exact ⟨(mul_le_mul_of_nonneg_left (coefficient_le l _ _) (Real.sqrt_nonneg _)).trans h,h⟩
  · simp only [l.gradient]
    exact stage

end CNSAV.Domain
