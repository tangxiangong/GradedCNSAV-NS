import CNSAV.MorreyBound
import CNSAV.GradientInterpolation
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Uniform convergence of the dyadic smoothed series and pointwise recovery of the no-slip boundary condition. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k l : Plane → ℝ} {X Y : Whole E}
variable {M H₀ D : ℝ}
open Scale

/-- Dyadic convolution of the zero extension converges uniformly to a
continuous representative when its weak gradient belongs to L⁴. -/
theorem continuous_of_four (hu : u ∈ dir Ω) (hg : grad Ω u ∈ finiteAt Ω Tensor (1/2)) :
    ∃ f : Plane → Plane, Continuous f ∧ f =ᵐ[volume] rep u := by
  obtain ⟨M,hm,hM⟩ := density_fourth
  let f (n : ℕ) := convolve (scaledDensity (((1/2:ℝ)^n)^2)) (spread Ω Plane u)
  let g (n : ℕ) := f (n+1)-f n
  let b (n : ℕ) := (1/2:ℝ)^n*(3*M*normAt (1/2) (grad Ω u))
  have hc (n) : Continuous (f n) :=
    ((scaled_density (show 0 < ((1/2:ℝ)^n)^2 by positivity)).smoothing _).continuous
  have hc' (n) : Continuous (g n) := (hc _).sub (hc _)
  have hb : Summable b := (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _
  have he (n : ℕ) (t : Plane) : ‖g n t‖ ≤ b n := by
    simp only [g,Pi.sub_apply,f,pow_succ]
    rw [show (1/2:ℝ)^n*(1/2)=(1/2:ℝ)^n/2 by ring]
    exact (quarter_difference hm hM hu hg (by positivity) t).trans_eq (by unfold b; ring)
  refine ⟨fun x => (∑' n, g n x)+f 0 x,(continuous_tsum hc' hb he).add (hc 0),?_⟩
  obtain ⟨σ,hσ,hg'⟩ := smooth_subsequence zero_lt_one (spread Ω Plane u)
  filter_upwards [hg',spread_ae u] with x hx hx'
  have ht := ((tendstoUniformly_tsum_nat hb he).tendsto_at x).add_const (f 0 x)
  have hv : Tendsto (fun n => f n x) atTop (𝓝 ((∑' n, g n x)+f 0 x)) := by
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    exact (congrArg (· + f 0 x) (Finset.sum_range_sub (fun i => f i x) n)).trans
      (sub_add_cancel _ _)
  have hw : Tendsto (fun n => f (σ n) x) atTop (𝓝 (spread Ω Plane u x)) := by
    simpa only [one_mul,f] using hx
  exact (tendsto_nhds_unique (hv.comp hσ.tendsto_atTop) hw).trans hx'

/-- The continuous representative of a zero extension vanishes at
every exterior point, including all vertices and sides of the polygon. -/
theorem continuous_exterior (hc : Continuous f) (he : f =ᵐ[volume] rep u) :
    ∀ x ∉ Ω.region, f x=0 := by
  let U := (closure Ω.region)ᶜ
  have ho : IsOpen U := isClosed_closure.isOpen_compl
  have ha : f =ᵐ[volume.restrict U] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem ho.measurableSet] with x hx hx'
    exact hx.trans (indicator_of_notMem (fun h => hx' (subset_closure h)) _)
  have h := Measure.eqOn_open_of_ae_eq ha ho hc.continuousOn continuousOn_const
  have h' := h.of_subset_closure hc.continuousOn continuousOn_const subset_closure Subset.rfl
  have e := Ω.convex.interior_closure_eq_interior_of_nonempty_interior
    (show (interior Ω.region).Nonempty by rw [Ω.isOpen.interior_eq]; exact Ω.nonempty)
  rw [Ω.isOpen.interior_eq] at e
  rw [show closure U=Ω.regionᶜ by rw [show U=(closure Ω.region)ᶜ from rfl,closure_compl,e]] at h'
  exact fun _ hx => h' hx

/-- H² supplies nodal values via interior interpolation of the
gradient and a first-order zero extension only. -/
theorem OrdinaryInterpolation.nodal_values (a : OrdinaryInterpolation Ω (1/2) C)
    (hc : 0 ≤ C) (hu : u ∈ strong Ω) :
    ∃ f : Plane → Plane, Continuous f ∧ (∀ x ∉ Ω.region, f x=0) ∧ f =ᵐ[area Ω] u := by
  have ha : OrdinaryInterpolation Ω (1-1/2) C := by norm_num; exact a
  obtain ⟨f,hf,he⟩ := continuous_of_four hu.1
    (ha.gradient hc ⟨by norm_num,by norm_num⟩ hu).1
  exact ⟨f,hf,continuous_exterior hf he,EventuallyEq.trans (ae_restrict_of_ae he) (rep_ae u)⟩

end CNSAV.Domain
