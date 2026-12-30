import CNSAV.TransportCancel
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! From time-null sets for individual tests to a common exceptional set in the solenoidal no-slip test space. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
namespace Energy
variable {V W : ℝ → space Ω} {D E : ℝ → space Ω →L[ℝ] ℝ}

/-- Momentum balance against every test, at almost every time. -/
def Momentum (T : ℝ) (V : ℝ → space Ω) (D : ℝ → space Ω →L[ℝ] ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ v : space Ω,
    D t v+⟪V t,v⟫+transport (mass Ω (V t)) (mass Ω (V t)) (mass Ω v)=0

/-- The ordinary weak momentum statement, allowing the exceptional
time set to depend on the spatial test. -/
def Individual (T : ℝ) (V : ℝ → space Ω) (D : ℝ → space Ω →L[ℝ] ℝ) : Prop :=
  ∀ v : space Ω, ∀ᵐ t ∂volume.restrict (Ioc 0 T),
    D t v+⟪V t,v⟫+transport (mass Ω (V t)) (mass Ω (V t)) (mass Ω v)=0

variable (a : Gagliardo Ω (1/2) C)
include a

/-- Continuity of the convection functional on arbitrary sequences
of tests converging in the homogeneous no-slip norm. -/
theorem test_limit (hu : u ∈ dir Ω) {v : space Ω} {w : ℕ → space Ω}
    (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun n => transport u u (mass Ω (w n))) atTop (𝓝 (transport u u (mass Ω v))) := by
  have hm := ((mass Ω).continuous.tendsto v).comp hw
  have hg : Tendsto (fun n => grad Ω (mass Ω (w n))) atTop (𝓝 (grad Ω (mass Ω v))) := by
    simp only [gradient]
    exact (continuous_subtype_val.tendsto _).comp hw
  have he := four_limit a (U := fun n => mass Ω (w n))
    (fun n => (member (w n)).1) (member v).1 hm hg
  have hx := (he.const_mul (normAt (1/2) u)).mul_const ‖grad Ω u‖
  rw [mul_zero,zero_mul] at hx
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hx
  rw [Real.norm_eq_abs,← right_sub a hu _ (member (w n)).1 (member v).1]
  exact holder a hu _ ((dir Ω).sub_mem (member _).1 (member _).1)

omit a in
private theorem countable_tests (X : Set (MatrixField Ω)) : ∃ S : Set X, S.Countable ∧ Dense S := by
  letI : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI := Lp.SecondCountableTopology (E := Tensor) (μ := area Ω) (p := 2)
  exact TopologicalSpace.exists_countable_dense X

/-- The energy test space is separable as a subspace of matrix L².
Continuity and a countable dense set allow arbitrary energy tests
after choosing the time outside a single null set. -/
theorem momentum_iff : Momentum T V D ↔ Individual T V D := by
  constructor
  · exact fun h v => h.mono fun t ht => ht v
  intro h
  obtain ⟨S,hs,hd⟩ := countable_tests (Ω := Ω) (space Ω : Set (MatrixField Ω))
  have he : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ v ∈ S,
      D t v+⟪V t,v⟫+transport (mass Ω (V t)) (mass Ω (V t)) (mass Ω v)=0 :=
    (ae_ball_iff hs).mpr (fun v _ => h v)
  filter_upwards [he] with t ht v
  obtain ⟨w,hw,hl⟩ := mem_closure_iff_seq_limit.mp (hd v)
  have ht₁ := ((D t).continuous.tendsto v).comp hl
  have ht₂ := (tendsto_const_nhds (x := V t)).inner (𝕜 := ℝ) hl
  have ht₃ := test_limit a (member (V t)).1 hl
  exact tendsto_nhds_unique ((ht₁.add ht₂).add ht₃)
    (tendsto_const_nhds.congr fun n => (ht (w n) (hw n)).symm)


end Energy

end CNSAV.Domain
