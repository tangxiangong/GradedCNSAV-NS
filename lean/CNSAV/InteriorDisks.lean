import CNSAV.ProfileScaling

/-! A concrete packing on a segment in the inner ball of any
admissible polygon. Index n corresponds to j=n+1 in the paper. -/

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

/-- The summable mass amplitude 2^(-j). -/
noncomputable def amplitude (n : ℕ) : ℝ := (1/2)^(n+1)

/-- Positivity of the mass weights. -/
theorem amplitude_pos (n : ℕ) : 0 < amplitude n := by unfold amplitude; positivity

/-- The amplitudes are summable even before using disjointness. -/
theorem amplitude_summable : Summable amplitude := by
  rw [show amplitude=(fun n => ((1:ℝ)/2)^n*(1/2)) by ext; rw [amplitude,pow_succ]]
  exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)).mul_right _

/-- Each later center is at most half as far from the accumulation
point as a given earlier center. -/
theorem amplitude_step (h : m < n) : amplitude n ≤ amplitude m/2 := by
  have he := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
    (show m+1+1 ≤ n+1 by omega)
  rw [pow_succ _ (m+1)] at he
  unfold amplitude
  linarith only [he]

/-- The physical radius c·2^(-j²), with c fixed by the inner ball. -/
noncomputable def diskRadius (B : Radii Ω) (n : ℕ) : ℝ := B.a/4*(1/2)^((n+1)^2)

/-- The physical center at distance a·2^(-j) from the accumulation point. -/
noncomputable def diskCenter (B : Radii Ω) (n : ℕ) : Plane :=
  B.center+(B.a*amplitude n) • axis 0

/-- Radius positivity on the entire infinite sequence. -/
theorem radius_pos (n : ℕ) : 0 < diskRadius B n := by
  have := B.pos
  unfold diskRadius
  positivity

/-- Radius compared with the distance to the accumulation point. -/
theorem radius_bound (n : ℕ) : diskRadius B n ≤ B.a*amplitude n/4 := by
  have he := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
    (show n+1 ≤ (n+1)^2 by nlinarith)
  unfold diskRadius amplitude
  linarith only [mul_le_mul_of_nonneg_left he B.pos.le]

/-- No disk crosses the boundary of the polygon. -/
theorem disk_inside (n : ℕ) : ball (diskCenter B n) (diskRadius B n) ⊆ Ω.region := by
  intro x hx
  apply B.inside
  rw [mem_ball] at hx ⊢
  apply (dist_triangle x (diskCenter B n) B.center).trans_lt
  have hc : dist (diskCenter B n) B.center=B.a*amplitude n := by
    rw [diskCenter,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (mul_pos B.pos (amplitude_pos n)),axis,EuclideanSpace.norm_single,norm_one,mul_one]
  have h₁ : amplitude n ≤ 1 := pow_le_one₀ (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)
  linarith only [hx,hc,radius_bound B n,B.pos,mul_le_mul_of_nonneg_left h₁ B.pos.le]

/-- Disjointness from the strict ordering of two disk indices. -/
theorem disk_order (hmn : m < n) :
    Disjoint (ball (diskCenter B m) (diskRadius B m)) (ball (diskCenter B n) (diskRadius B n)) := by
  apply ball_disjoint_ball
  rw [dist_eq_norm,diskCenter,diskCenter,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,Real.norm_eq_abs,axis,EuclideanSpace.norm_single,norm_one,mul_one]
  apply le_trans _ (le_abs_self _)
  linarith only [radius_bound B n,radius_bound B m,mul_pos B.pos (amplitude_pos m),
    mul_le_mul_of_nonneg_left (amplitude_step hmn) B.pos.le]

/-- All the open disks are pairwise disjoint. -/
theorem disks_disjoint (hmn : m ≠ n) :
    Disjoint (ball (diskCenter B m) (diskRadius B m)) (ball (diskCenter B n) (diskRadius B n)) :=
  hmn.lt_or_gt.elim (disk_order B) (fun h => (disk_order B h).symm)

/-- The mass coefficient squared divided by the physical radius
diverges at least geometrically on the tail. -/
theorem disk_growth : Tendsto (fun n => amplitude n^2/diskRadius B n) atTop atTop := by
  have ha := B.pos
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
    (show 0 < (B.a/4)⁻¹ by positivity)
  apply tendsto_atTop_mono' _ _ h
  filter_upwards [eventually_ge_atTop 2] with n hn
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show n+(n+1)*2 ≤ (n+1)^2 by nlinarith)
  rw [pow_add,pow_mul] at he
  unfold amplitude diskRadius
  simp only [one_div,inv_pow]
  field_simp
  nlinarith only [he]

end CNSAV.Domain
