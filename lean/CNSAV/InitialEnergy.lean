import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Initial-layer estimates from the semidiscrete mass identity.
The finite element approximation, dual pairing, and weighted differential
inequalities enter as analytic inputs. -/
namespace CNSAV.InitialEnergy
open scoped RealInnerProductSpace
open MeasureTheory Set intervalIntegral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Subtracting the same smooth comparison field at both times in the
mass energy identity exposes just one dual pairing. -/
theorem comparison_identity (u₀ u z : V) {d : ℝ}
    (energy : ‖u‖^2+2*d = ‖u₀‖^2) :
    ‖u-z‖^2+2*d = ‖u₀-z‖^2+2*⟪u₀-u,z⟫ := by
  rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_left]
  linarith only [energy]

/-- Apply the initial approximation and the integrated dual pairing
bound to the comparison energy. -/
theorem comparison_bound (u₀ u z : V) {d ρ C t : ℝ}
    (energy : ‖u‖^2+2*d = ‖u₀‖^2) (initial : ‖u₀-z‖ ≤ ρ)
    (pairing : 2*⟪u₀-u,z⟫ ≤ C*Real.sqrt t) :
    ‖u-z‖^2+2*d ≤ ρ^2+C*Real.sqrt t := by
  rw [comparison_identity u₀ u z energy]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) initial 2) pairing

private theorem comparison_window {ε T C ρ : ℝ}
    (hε : 0 < ε) (hT : 0 < T) (hC : 0 ≤ C) (hρ : ρ^2 ≤ ε/2) :
    ∃ b, 0 < b ∧ b ≤ T ∧ ∀ t ≤ b, ρ^2+C*Real.sqrt t ≤ ε := by
  let B := ε/(2*(1+C))
  have hB : 0 < B := by dsimp [B]; positivity
  let b := min T (B^2)
  refine ⟨b,lt_min hT (sq_pos_of_pos hB),min_le_left _ _,?_⟩
  intro t htb
  have hs : Real.sqrt t ≤ B := by
    have h := Real.sqrt_le_sqrt (htb.trans (min_le_right _ _))
    simpa only [Real.sqrt_sq hB.le] using h
  have hc := mul_le_mul_of_nonneg_left hs hC
  have hd : B*(2*(1+C)) = ε := by
    dsimp only [B]
    exact div_mul_cancel₀ _ (by positivity)
  nlinarith only [hρ,hc,hd,hB.le]

/-- A uniform approximation of the initial data and a dual pairing
estimate uniform in the discrete space give uniform smallness of the
comparison energy and cumulative dissipation on a short interval.
The discrete Hilbert spaces may vary with the mesh index. -/
theorem uniform_initial_energy {I : Type*} {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (U : (i : I) → ℝ → E i) (g₀ : I → ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (energy : ∀ i t, 0 ≤ t → t ≤ T →
      ‖U i t‖^2+2*(∫ s in 0..t, g₀ i s) = ‖U i 0‖^2)
    (approx : ∀ ρ > 0, ∃ (z : (i : I) → E i) (C : ℝ), 0 ≤ C ∧
      (∀ i, ‖U i 0-z i‖ ≤ ρ) ∧
      ∀ i t, 0 ≤ t → t ≤ T → 2*⟪U i 0-U i t,z i⟫ ≤ C*Real.sqrt t) :
    ∀ ε > 0, ∃ (z : (i : I) → E i) (b : ℝ), 0 < b ∧ b ≤ T ∧
      ∀ i t, 0 ≤ t → t ≤ b → ‖U i t-z i‖^2+2*(∫ s in 0..t, g₀ i s) ≤ ε := by
  intro ε hε
  let ρ := Real.sqrt (ε/2)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨z,C,C₀,hz,pairing⟩ := approx ρ hρ
  have hρsq : ρ^2 = ε/2 := Real.sq_sqrt (by positivity)
  obtain ⟨b,hb,hbT,hsmall⟩ := comparison_window hε hT C₀ hρsq.le
  refine ⟨z,b,hb,hbT,?_⟩
  intro i t ht htb
  exact (comparison_bound (U i 0) (U i t) (z i)
    (energy i t ht (htb.trans hbT)) (hz i) (pairing i t ht (htb.trans hbT))).trans (hsmall t htb)

/-- In particular the initial Dirichlet energy integral is small uniformly
over the discrete spaces. The initial norm comparison need not be included
in the conclusion. -/
theorem uniform_initial_dissipation {I : Type*} {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (U : (i : I) → ℝ → E i) (g₀ : I → ℝ → ℝ) {T : ℝ} (hT : 0 < T)
    (energy : ∀ i t, 0 ≤ t → t ≤ T →
      ‖U i t‖^2+2*(∫ s in 0..t, g₀ i s) = ‖U i 0‖^2)
    (approx : ∀ ρ > 0, ∃ (z : (i : I) → E i) (C : ℝ), 0 ≤ C ∧
      (∀ i, ‖U i 0-z i‖ ≤ ρ) ∧
      ∀ i t, 0 ≤ t → t ≤ T → 2*⟪U i 0-U i t,z i⟫ ≤ C*Real.sqrt t) :
    ∀ ε > 0, ∃ b, 0 < b ∧ b ≤ T ∧
      ∀ i t, 0 ≤ t → t ≤ b → (∫ s in 0..t, g₀ i s) ≤ ε := by
  intro ε hε
  obtain ⟨z,b,hb,hbT,bd⟩ := uniform_initial_energy U g₀ hT energy approx (2*ε) (by positivity)
  exact ⟨b,hb,hbT,fun i t ht htb => by linarith only [bd i t ht htb,sq_nonneg ‖U i t-z i‖]⟩

/-- Derive the squared weighted spatial comparison from the interpolation
inequality for the difference and the two Stokes bounds. Here `size` can
be the sum of the two supremum norms and the Dirichlet norm. -/
theorem weighted_comparison_from_interpolation (Stokes : V →ₗ[ℝ] V) (size : V → ℝ)
    (u z : V) {t A B C : ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A)
    (size_nonneg : 0 ≤ size u) (triangle : size u ≤ size (u-z)+size z)
    (interp : (size (u-z))^2 ≤ A*‖u-z‖*‖Stokes (u-z)‖)
    (smoothed : t*‖Stokes u‖ ≤ B) (approx_stokes : ‖Stokes z‖ ≤ C)
    (approx_size : 2*(size z)^2 ≤ C) :
    (Real.sqrt t*size u)^2 ≤ (2*A)*‖u-z‖*(B+C*t)+C*t := by
  have stiffness : t*‖Stokes (u-z)‖ ≤ B+C*t := by
    rw [map_sub]
    have h := mul_le_mul_of_nonneg_left (norm_sub_le (Stokes u) (Stokes z)) ht
    have hz := mul_le_mul_of_nonneg_left approx_stokes ht
    nlinarith only [h,hz,smoothed]
  have sum_sq : (size u)^2 ≤ 2*(size (u-z))^2+2*(size z)^2 := by
    have h := pow_le_pow_left₀ size_nonneg triangle 2
    nlinarith only [h,sq_nonneg (size (u-z)-size z)]
  have scaled := mul_le_mul_of_nonneg_left sum_sq ht
  have interp' := mul_le_mul_of_nonneg_left interp ht
  have stiffness' := mul_le_mul_of_nonneg_left stiffness (mul_nonneg hA (norm_nonneg (u-z)))
  have z' := mul_le_mul_of_nonneg_left approx_size ht
  rw [mul_pow,Real.sq_sqrt ht]
  nlinarith only [scaled,interp',stiffness',z']

/-- The weighted maximum also becomes uniformly small when the spatial
interpolation bound has the form obtained by comparing with a smooth
approximation. Only its constant multiplying the comparison mass norm at
zero must be independent of the approximant. -/
theorem uniform_initial_weighted_max {I : Type*} {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (U : (i : I) → ℝ → E i) (g₀ weightedMax : I → ℝ → ℝ) {T A B : ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (nonneg : ∀ i t, 0 ≤ t → t ≤ T → 0 ≤ ∫ s in 0..t, g₀ i s)
    (energy : ∀ i t, 0 ≤ t → t ≤ T →
      ‖U i t‖^2+2*(∫ s in 0..t, g₀ i s) = ‖U i 0‖^2)
    (approx : ∀ ρ > 0, ∃ (z : (i : I) → E i) (C : ℝ), 0 ≤ C ∧
      (∀ i, ‖U i 0-z i‖ ≤ ρ) ∧
      ∀ i t, 0 ≤ t → t ≤ T → 2*⟪U i 0-U i t,z i⟫ ≤ C*Real.sqrt t ∧
        (weightedMax i t)^2 ≤ A*‖U i t-z i‖*(B+C*t)+C*t) :
    ∀ ε > 0, ∃ b, 0 < b ∧ b ≤ T ∧
      ∀ i t, 0 ≤ t → t ≤ b → |weightedMax i t|+(∫ s in 0..t, g₀ i s) ≤ ε := by
  intro ε hε
  let η := ε/2
  have hη : 0 < η := by positivity
  let D := A*(B+1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let r := η^2/(2*(1+D))
  have hr : 0 < r := by dsimp [r]; positivity
  let tol := min (r^2) (2*η)
  have htol : 0 < tol := lt_min (sq_pos_of_pos hr) (by positivity)
  let ρ := Real.sqrt (tol/2)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨z,C,C₀,hz,pairing⟩ := approx ρ hρ
  have hρsq : ρ^2 = tol/2 := Real.sq_sqrt (by positivity)
  obtain ⟨b₀,hb₀,hb₀T,window⟩ := comparison_window htol hT C₀ hρsq.le
  let b := min b₀ (min (1/(1+C)) (η^2/(2*(1+C))))
  have hb : 0 < b := lt_min hb₀ (lt_min (by positivity) (by positivity))
  have hbb₀ : b ≤ b₀ := min_le_left _ _
  have hbT := hbb₀.trans hb₀T
  refine ⟨b,hb,hbT,?_⟩
  intro i t ht htb
  have hT' := htb.trans hbT
  obtain ⟨pair,interpolation⟩ := pairing i t ht hT'
  have q := (comparison_bound (U i 0) (U i t) (z i)
    (energy i t ht hT') (hz i) pair).trans (window t (htb.trans hbb₀))
  have mass_sq : ‖U i t-z i‖^2 ≤ r^2 := by
    have h := q.trans (min_le_left (r^2) (2*η))
    linarith only [h,nonneg i t ht hT']
  have mass : ‖U i t-z i‖ ≤ r := (sq_le_sq₀ (norm_nonneg _) hr.le).mp mass_sq
  have integrated : (∫ s in 0..t, g₀ i s) ≤ η := by
    have h := q.trans (min_le_right (r^2) (2*η))
    linarith only [h,sq_nonneg ‖U i t-z i‖]
  have ht_inv := htb.trans ((min_le_right _ _).trans (min_le_left _ _) :
    b ≤ 1/(1+C))
  have ht_sq := htb.trans ((min_le_right _ _).trans (min_le_right _ _) :
    b ≤ η^2/(2*(1+C)))
  have hct₁ : C*t ≤ 1 := by
    have := (le_div_iff₀ (show 0 < 1+C by positivity)).mp ht_inv
    linarith only [this,ht]
  have hct₂ : C*t ≤ η^2/2 := by
    have := (le_div_iff₀ (show 0 < 2*(1+C) by positivity)).mp ht_sq
    linarith only [this,ht]
  have hDr : D*r ≤ η^2/2 := by
    have h : r*(2*(1+D)) = η^2 := by dsimp only [r]; exact div_mul_cancel₀ _ (by positivity)
    linarith only [h,hr.le]
  have term : A*‖U i t-z i‖*(B+C*t) ≤ D*r := by
    have h := mul_le_mul mass (add_le_add_left hct₁ B) (by positivity) hr.le
    dsimp only [D]
    nlinarith only [mul_le_mul_of_nonneg_left h hA]
  have hm : |weightedMax i t| ≤ η := by
    apply (sq_le_sq₀ (abs_nonneg _) hη.le).mp
    rw [sq_abs]
    linarith only [interpolation,term,hDr,hct₂]
  dsimp only [η] at hm integrated
  linarith only [hm,integrated]

/-- Apply the weighted comparison directly with a family of discrete Stokes
operators and spatial norms. The smooth approximation may have arbitrarily
large but finite spatial constants, independent of the mesh index. -/
theorem uniform_initial_weighted_from_interpolation {I : Type*} {E : I → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (U : (i : I) → ℝ → E i) (g₀ : I → ℝ → ℝ)
    (Stokes : (i : I) → E i →ₗ[ℝ] E i) (size : (i : I) → E i → ℝ) {T A B : ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (nonneg : ∀ i t, 0 ≤ t → t ≤ T → 0 ≤ ∫ s in 0..t, g₀ i s)
    (energy : ∀ i t, 0 ≤ t → t ≤ T →
      ‖U i t‖^2+2*(∫ s in 0..t, g₀ i s) = ‖U i 0‖^2)
    (size_nonneg : ∀ i w, 0 ≤ size i w)
    (triangle : ∀ i u z, size i u ≤ size i (u-z)+size i z)
    (interp : ∀ i w, (size i w)^2 ≤ A*‖w‖*‖Stokes i w‖)
    (smoothed : ∀ i t, 0 ≤ t → t ≤ T → t*‖Stokes i (U i t)‖ ≤ B)
    (approx : ∀ ρ > 0, ∃ (z : (i : I) → E i) (C : ℝ), 0 ≤ C ∧
      (∀ i, ‖U i 0-z i‖ ≤ ρ ∧ ‖Stokes i (z i)‖ ≤ C ∧ 2*(size i (z i))^2 ≤ C) ∧
      ∀ i t, 0 ≤ t → t ≤ T → 2*⟪U i 0-U i t,z i⟫ ≤ C*Real.sqrt t) :
    ∀ ε > 0, ∃ b, 0 < b ∧ b ≤ T ∧
      ∀ i t, 0 ≤ t → t ≤ b →
        Real.sqrt t*size i (U i t)+(∫ s in 0..t, g₀ i s) ≤ ε := by
  let w := fun i t => Real.sqrt t*size i (U i t)
  have small := uniform_initial_weighted_max U g₀ w hT
    (A := 2*A) (mul_nonneg (by norm_num) hA) hB nonneg energy (by
      intro ρ hρ
      obtain ⟨z,C,hC,hz,pairing⟩ := approx ρ hρ
      refine ⟨z,C,hC,fun i => (hz i).1,fun i t ht htT =>
        ⟨pairing i t ht htT,?_⟩⟩
      exact weighted_comparison_from_interpolation (Stokes i) (size i) (U i t) (z i)
        ht hA (size_nonneg _ _) (triangle _ _ _) (interp _ _) (smoothed i t ht htT)
        (hz i).2.1 (hz i).2.2)
  intro ε hε
  obtain ⟨b,hb,hbT,bd⟩ := small ε hε
  exact ⟨b,hb,hbT,fun i t ht htB => (add_le_add_right (le_abs_self _) _).trans (bd i t ht htB)⟩

/-- Integrate the three weighted differential estimates from the
semidiscrete energy analysis. The weighted endpoint terms at zero vanish,
and the nonnegative terms at the right endpoint can be dropped. -/
theorem derivative_dissipation
    (g₀ d₀ y₁ g₁ dg dy : ℝ → ℝ) {b C : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C)
    (regg : ContinuousOn g₀ (Icc 0 b)) (regd : ContinuousOn d₀ (Icc 0 b))
    (regy : ContinuousOn y₁ (Icc 0 b)) (regg₁ : ContinuousOn g₁ (Icc 0 b))
    (regdg : ContinuousOn dg (Icc 0 b)) (regdy : ContinuousOn dy (Icc 0 b))
    (derivg : ∀ s ∈ Icc 0 b, HasDerivAt (fun t => t*g₀ t) (dg s) s)
    (derivy : ∀ s ∈ Icc 0 b, HasDerivAt (fun t => t^2*y₁ t) (dy s) s)
    (g_nonneg : 0 ≤ g₀ b) (y_nonneg : 0 ≤ y₁ b)
    (first : ∀ s ∈ Icc 0 b, dg s+s*d₀ s ≤ C*g₀ s)
    (middle : ∀ s ∈ Icc 0 b, s*y₁ s ≤ C*(s*d₀ s+g₀ s))
    (last : ∀ s ∈ Icc 0 b, dy s+s^2*g₁ s ≤ 2*s*y₁ s+C*g₀ s) :
    (∫ s in 0..b, s^2*g₁ s) ≤ (2*C*(C+1)+C)*(∫ s in 0..b, g₀ s) := by
  have gg : IntervalIntegrable g₀ volume 0 b := regg.intervalIntegrable_of_Icc hb
  have dd : IntervalIntegrable (fun s => s*d₀ s) volume 0 b :=
    (continuousOn_id.mul regd).intervalIntegrable_of_Icc hb
  have yy : IntervalIntegrable (fun s => s*y₁ s) volume 0 b :=
    (continuousOn_id.mul regy).intervalIntegrable_of_Icc hb
  have gg₁ : IntervalIntegrable (fun s => s^2*g₁ s) volume 0 b :=
    ((continuousOn_id.pow 2).mul regg₁).intervalIntegrable_of_Icc hb
  have gd : IntervalIntegrable dg volume 0 b := regdg.intervalIntegrable_of_Icc hb
  have yd : IntervalIntegrable dy volume 0 b := regdy.intervalIntegrable_of_Icc hb
  have sub_g := integral_eq_sub_of_hasDerivAt
    (fun t ht => derivg t (by simpa only [uIcc_of_le hb] using ht)) gd
  have sub_y := integral_eq_sub_of_hasDerivAt
    (fun t ht => derivy t (by simpa only [uIcc_of_le hb] using ht)) yd
  simp only [zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0)] at sub_g sub_y
  have a := integral_mono_on hb (gd.add dd) (gg.const_mul C) first
  rw [integral_add gd dd,intervalIntegral.integral_const_mul,sub_g] at a
  have b₁ := integral_mono_on hb yy ((dd.add gg).const_mul C) middle
  rw [intervalIntegral.integral_const_mul,integral_add dd gg] at b₁
  have c := integral_mono_on hb (yd.add gg₁) ((yy.const_mul 2).add (gg.const_mul C))
    (fun s hs => by simpa only [mul_assoc] using last s hs)
  rw [integral_add yd gg₁,integral_add (yy.const_mul 2) (gg.const_mul C),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,sub_y] at c
  have D : (∫ s in 0..b, s*d₀ s) ≤ C*(∫ s in 0..b, g₀ s) := by
    linarith only [a,mul_nonneg hb g_nonneg]
  have Y : (∫ s in 0..b, s*y₁ s) ≤ C*(C+1)*(∫ s in 0..b, g₀ s) := by
    have h := mul_le_mul_of_nonneg_left D hC
    nlinarith only [b₁,h]
  nlinarith only [c,Y,mul_nonneg (sq_nonneg b) y_nonneg]

/-- Uniform smallness of the zeroth energy integral transfers to the
weighted first derivative integral through a uniform comparison constant. -/
theorem uniform_derivative_dissipation {I : Type*} (g₀ g₁ : I → ℝ → ℝ)
    {T C : ℝ} (hC : 0 ≤ C)
    (zeroth : ∀ ε > 0, ∃ b, 0 < b ∧ b ≤ T ∧
      ∀ i t, 0 ≤ t → t ≤ b → (∫ s in 0..t, g₀ i s) ≤ ε)
    (derivative : ∀ i t, 0 ≤ t → t ≤ T →
      (∫ s in 0..t, s^2*g₁ i s) ≤ C*(∫ s in 0..t, g₀ i s)) :
    ∀ ε > 0, ∃ b, 0 < b ∧ b ≤ T ∧
      ∀ i t, 0 ≤ t → t ≤ b →
        (∫ s in 0..t, g₀ i s)+(∫ s in 0..t, s^2*g₁ i s) ≤ ε := by
  intro ε hε
  have hc : 0 < 1+C := by positivity
  obtain ⟨b,hb,hbT,small⟩ := zeroth (ε/(1+C)) (by positivity)
  refine ⟨b,hb,hbT,fun i t ht htb => ?_⟩
  have d := derivative i t ht (htb.trans hbT)
  have s := (le_div_iff₀ hc).mp (small i t ht htb)
  linarith only [d,s]

/-- Attach the first derivative integral to the existing uniform estimate
for the weighted spatial maximum and the zeroth Dirichlet integral. -/
theorem uniform_weighted_and_derivative {I : Type*} (g₀ g₁ weightedMax : I → ℝ → ℝ)
    {T C : ℝ} (hC : 0 ≤ C)
    (nonneg : ∀ i t, 0 ≤ t → t ≤ T → 0 ≤ weightedMax i t)
    (zeroth : ∀ ε > 0, ∃ b, 0 < b ∧ b ≤ T ∧
      ∀ i t, 0 ≤ t → t ≤ b → weightedMax i t + (∫ s in 0..t, g₀ i s) ≤ ε)
    (derivative : ∀ i t, 0 ≤ t → t ≤ T →
      (∫ s in 0..t, s^2*g₁ i s) ≤ C*(∫ s in 0..t, g₀ i s)) :
    ∀ ε > 0, ∃ b, 0 < b ∧ b ≤ T ∧
      ∀ i t, 0 ≤ t → t ≤ b → weightedMax i t +
        (∫ s in 0..t, g₀ i s)+(∫ s in 0..t, s^2*g₁ i s) ≤ ε := by
  intro ε hε
  have hc : 0 < 1+C := by positivity
  obtain ⟨b,hb,hbT,small⟩ := zeroth (ε/(1+C)) (by positivity)
  refine ⟨b,hb,hbT,fun i t ht htb => ?_⟩
  have d := derivative i t ht (htb.trans hbT)
  have s := (le_div_iff₀ hc).mp (small i t ht htb)
  nlinarith only [d,s,mul_nonneg hC (nonneg i t ht (htb.trans hbT))]

end CNSAV.InitialEnergy
