import CNSAV.DiskSeries

/-! Exact localization of the weak pairing of the rough
series. Every cross term vanishes already on finite partial sums. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
open Metric
variable {c d : Plane} {r s : ℝ}
variable (B : Radii Ω) {m n : ℕ} {a : ℝ}

/-- Quadratic response to rescaling both arguments. -/
theorem weakLoad_scale (a : ℝ) (u z : Velocity Ω) :
    weakLoad (a • u) (a • u) z=a^2*weakLoad u u z := by
  rw [weakLoad,weakLoad,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

/-- For the nth test only the nth summand survives in both slots,
including for the L² limit of all the finite partial sums. -/
theorem Profile.single (hf : Profile f) (hk : Profile k) (n : ℕ) :
    weakLoad (hf.series B) (hf.series B) (hk.disk B n)=
      weakLoad (hf.term B n) (hf.term B n) (hk.disk B n) := by
  have he := (hf.summable B).hasSum
  have h := weakLoad_tendsto he he (hk.disk B n)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop ({n} : Finset ℕ)] with I hI
  have hn : n ∈ I := hI (Finset.mem_singleton_self n)
  symm
  rw [weakLoad,map_sum,sum_inner,Finset.sum_eq_single_of_mem n hn]
  · rw [inner_sum,Finset.sum_eq_single_of_mem n hn,weakLoad]
    intro m _ hm
    exact neg_eq_zero.mp (hf.disjoint_pair B hk hm (hf.term B n)).2
  · intro m _ hm
    exact neg_eq_zero.mp (hf.disjoint_pair B hk hm _).1

/-- After mass normalization the local pairing is inversely
proportional to the radius, multiplied by the squared amplitude. -/
theorem Profile.series_pair (hf : Profile f) (hk : Profile k) (hd : TraceDensity Ω)
    (a : ℝ) (n : ℕ) :
    weakLoad (a • hf.series B) (a • hf.series B) (hk.disk B n)=
      a^2*profilePair f k*(amplitude n^2/diskRadius B n) := by
  have hr := radius_pos B n
  rw [weakLoad_scale,hf.single B hk,term,weakLoad_scale,disk,disk,
    hf.pair hr (disk_inside B n) hk hd]
  field_simp

/-- The test norms are bounded in H¹ independently of the disk. -/
theorem Profile.test_uniform (hk : Profile k) (n : ℕ) :
    firstNorm (hk.disk B n) ≤ B.a*planeSize k+planeSize (jacobian k) := by
  have hr := radius_pos B n
  have hi := disk_inside B n
  have h₀ := pow_le_one₀ (n := (n+1)^2) (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  have ht : diskRadius B n ≤ B.a := by
    unfold diskRadius
    linarith only [B.pos,mul_le_mul_of_nonneg_left h₀ B.pos.le]
  rw [firstNorm,disk,hk.mass hr hi,hk.dirichlet hr hi]
  exact add_le_add_right (mul_le_mul_of_nonneg_right ht (show 0 ≤ planeSize k from Real.sqrt_nonneg _)) _

end CNSAV.Domain
