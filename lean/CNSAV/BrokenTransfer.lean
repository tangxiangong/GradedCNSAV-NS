import CNSAV.Broken
import CNSAV.SobolevCouples

/-! Conversion from a whole-plane two-point estimate to the ordinary
Sobolev norm of the restricted field. The estimate is insensitive
to the values chosen on the element skeleton. -/

namespace CNSAV.FEM
open Set MeasureTheory
open scoped BigOperators

variable {Y : Type*} [NormedAddCommGroup Y] {r h A : ℝ} {n : ℕ}
open Filter

/-- Changing a representative on a null set leaves its two-point
density unchanged almost everywhere, even on the whole plane. -/
theorem differences_congr {u v : Plane → Y} (h : u =ᵐ[volume] v) (r : ℝ) :
    differences r u =ᵐ[volume] differences r v := by
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,Measure.quasiMeasurePreserving_snd.ae h]
    with p hp hq
  exact congrArg₂ (fun x y => ‖x-y‖^2/‖p.1-p.2‖^(2+2*r)) hp hq

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : ClassNorm W} {R : Submodule ℝ W} {lo : W → ℝ} {rep : W → Plane → Y}

/-- Classical Slobodeckij characterization in one direction. Restriction
does not increase the double integral. For the higher space, rep is
the zero-extended gradient and R the no-slip space. -/
def Criterion (R : Submodule ℝ W) (lo : W → ℝ) (rep : W → Plane → Y)
    (M : ClassNorm W) (r A : ℝ) :=
  ∀ x ∈ R, Integrable (differences r (rep x)) →
    x ∈ M.space ∧ M.size x^2 ≤ A*(lo x^2+seminormSq r (rep x))

/-- Coefficient independent of the triangulation and of its cardinality. -/
noncomputable def brokenCost (r A : ℝ) :=
  Real.sqrt (A*((A^r)^2+2*cellFactor r A))

private theorem size_bound {u v : ℝ} (hr : 0 < r) (hh : 0 < h) (ha : h ≤ A)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    A*(u^2+2*cellFactor r A*h^(-2*r)*(u^2+h^2*v^2)) ≤
    (brokenCost r A*h^(-r)*(u+h*v))^2 := by
  have hA := hh.trans_le ha
  have hc := cellFactor_pos hA r
  have h₁ : 1 ≤ A^r*h^(-r) := by
    rw [Real.rpow_neg hh.le,← div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos hh _)]
    exact Real.rpow_le_rpow hh.le ha hr.le
  have h₂ := mul_le_mul h₁ (le_add_of_nonneg_right (mul_nonneg hh.le hv) : u ≤ u+h*v)
    hu (zero_le_one.trans h₁)
  rw [one_mul] at h₂
  have h₃ : u^2+h^2*v^2 ≤ (u+h*v)^2 := by linarith only [mul_nonneg hu (mul_nonneg hh.le hv)]
  have he : h^(-2*r)=(h^(-r))^2 := by
    rw [← Real.rpow_mul_natCast hh.le]; push_cast; congr 1; ring
  rw [brokenCost,mul_pow,mul_pow,Real.sq_sqrt (by positivity),he]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu h₂ 2) hA.le,
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ A*cellFactor r A*(h^(-r))^2)]

variable [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {Ω : Polygon} {mesh : Triangulation Ω n h A} {x : W} {u v : ℝ}

/-- The broken H^r estimate for a field or gradient. The h upper bound
only enters in the inhomogeneous, lower-order part of the norm. -/
theorem broken_norm (crit : Criterion R lo rep M r A) (hx : x ∈ R)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) (ref : ReferenceExtension Y r A)
    (hh : 0 < h) (ha : h ≤ A) (b : Pieces mesh Y)
    (hb : assemble b.value =ᵐ[volume] rep x)
    (hl : 0 ≤ lo x) (hu : lo x ≤ u) (hv : 0 ≤ v)
    (mass : b.mass ≤ u^2) (energy : b.energy ≤ v^2) :
    x ∈ M.space ∧ M.size x ≤ brokenCost r A*h^(-r)*(u+h*v) := by
  have hA := hh.trans_le ha
  have hc := cellFactor_pos hA r
  obtain ⟨hi,he⟩ := b.broken hr ref
  have hd := differences_congr hb r
  obtain ⟨hs,hn⟩ := crit _ hx (hi.congr hd)
  have hp := hl.trans hu
  refine ⟨hs,(sq_le_sq₀ (M.nonneg _) (by unfold brokenCost; positivity)).mp ?_⟩
  apply hn.trans
  apply le_trans _ (size_bound hr.1 hh ha hp hv)
  apply mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ hl hu 2) _) hA.le
  rw [seminormSq,← integral_congr_ae hd]
  exact he.trans (mul_le_mul_of_nonneg_left
    (add_le_add mass (mul_le_mul_of_nonneg_left energy (sq_nonneg _))) (by positivity))

end CNSAV.FEM
