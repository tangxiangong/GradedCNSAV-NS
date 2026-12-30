import CNSAV.SmoothSeries
import CNSAV.PolynomialSup
import CNSAV.ApproximateIdentity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! An essential-supremum bound at any positive scale for no-slip fields with gradient in L⁴. -/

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

/-- A subsequence of the successive quarter-radius convolutions
converges pointwise almost everywhere to the given whole-plane mass field. -/
theorem smooth_subsequence (hp : 0 < s) (x : Whole Plane) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ t ∂volume, Tendsto
      (fun n => convolve (scaledDensity ((s*(1/2:ℝ)^(σ n))^2)) x t) atTop (𝓝 (x t)) := by
  let d := fun (n : ℕ) => (s*(1/2:ℝ)^n)^2
  have hd (n) : 0 < d n := by unfold d; positivity
  have hh : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [d] using (hh.const_mul s).pow 2,Eventually.of_forall hd⟩
  have ht := (regularize_limit x).comp hl
  obtain ⟨σ,hσ,hg⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have he (n) : regularize Plane (d n) x =ᵐ[volume] convolve (scaledDensity (d n)) x := by
    rw [regularize_eq (hd n)]
    exact (scaled_density (hd n)).toKernel.mass_ae x
  refine ⟨σ,hσ,?_⟩
  filter_upwards [hg,ae_all_iff.mpr he] with t h₁ h₂
  exact h₁.congr' (Eventually.of_forall fun n => h₂ (σ n))

private theorem smooth_ae_bound (hp : 0 < s) (x : Whole Plane)
    (h : ∀ (n : ℕ) (t : Plane), ‖convolve (scaledDensity ((s*(1/2:ℝ)^n)^2)) x t‖ ≤ D) :
    ∀ᵐ t ∂volume, ‖x t‖ ≤ D := by
  obtain ⟨σ,_,hg⟩ := smooth_subsequence hp x
  filter_upwards [hg] with t ht
  exact le_of_tendsto ht.norm (Eventually.of_forall fun n => h (σ n) t)

/-- The L² and L⁴ contributions, with independent positive scale s.
Only the first weak derivatives were extended by zero. -/
theorem bounded_of_four (hm : 1 ≤ M) (hM : ∀ p, ‖density p‖ ≤ M^4)
    (hu : u ∈ dir Ω) (hg : grad Ω u ∈ finiteAt Ω Tensor (1/2)) (hp : 0 < s) :
    u ∈ bounded Ω ∧ normAt 0 u ≤
      (M/s)^2*‖u‖ + 6*s*M*normAt (1/2) (grad Ω u) := by
  have h := smooth_ae_bound hp (spread Ω Plane u) (quarter_bound hm hM hu hg hp)
  have h₀ := zero_lt_one.trans_le hm
  have h₁ := normAt_nonneg (1/2) (grad Ω u)
  apply sup_bound (by positivity)
  filter_upwards [ae_restrict_of_ae h,ae_restrict_of_ae (spread_ae u),rep_ae u] with z hz he he'
  rwa [← he',← he]

end CNSAV.Domain
