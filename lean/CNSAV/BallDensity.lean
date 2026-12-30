import CNSAV.StripWeight

/-! Uniform lower area density on the polygon and on the full plane. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Critical
variable {r p c d a b S D M : ℝ} {μ : Measure Plane}
    {x y : Plane} {E : Type*} [NormedAddCommGroup E] {f : Plane → E} {n : ℕ}
open BoundaryStrip

/-- Lower area bound through radius one, with finite balls, for averaging at a.e. point. -/
def Density (μ : Measure Plane) (c : ℝ) : Prop :=
  0 < c ∧ ∀ᵐ x ∂μ, ∀ d ∈ Ioc (0:ℝ) 1,
    c*d^2 ≤ μ.real (ball x d) ∧ μ (ball x d) ≠ ⊤

/-- Homogeneity of planar ball area verifies density for Lebesgue measure. -/
theorem full_density : ∃ c, Density volume c := by
  refine ⟨volume.real (ball (0 : Plane) 1),
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne,
    Eventually.of_forall fun x d hd => ⟨?_,measure_ball_lt_top.ne⟩⟩
  have h := Measure.addHaar_ball_mul_of_pos volume x hd.1 1
  have hp := hd.1
  rw [mul_one] at h
  rw [measureReal_def,measureReal_def,h,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  simp [Plane,finrank_euclideanSpace,mul_comm]

/-- Interior ball of radius proportional to `d` contained in the intersection
with the averaging ball. The center is a convex combination. -/
theorem inner_ball (B : Radii Ω) (hx : x ∈ Ω.region)
    (hd : d ∈ Ioo (0:ℝ) (1/2)) :
    ball (B.shrink d x) (B.a*d) ⊆ ball x ((B.a+B.b)*d) ∩ Ω.region := by
  intro y hy
  have h := mem_ball.mp hy
  have hm : dist (B.shrink d x) x ≤ B.b*d := by
    rw [dist_eq_norm,show B.shrink d x-x=d • (B.center-x) by unfold Radii.shrink; module,
      norm_smul,Real.norm_of_nonneg hd.1.le,← dist_eq_norm,dist_comm,mul_comm B.b]
    exact mul_le_mul_of_nonneg_left (mem_ball.mp (B.outside hx)).le hd.1.le
  refine ⟨mem_ball.mpr ((dist_triangle y (B.shrink d x) x).trans_lt ?_),?_⟩
  · rw [add_mul]
    exact add_lt_add_of_lt_of_le h hm
  · rw [dist_eq_norm] at h
    simpa only [add_sub_cancel] using B.support hd (subset_closure hx) h.le

/-- Density at the boundary of any admissible polygon depends only on
the two radii. No smooth-boundary assumption enters. -/
theorem region_density (Ω : Polygon) : ∃ c, Density (area Ω) c := by
  obtain ⟨B⟩ := Ω.radii
  let L := 3+B.a+B.b
  have ha := B.pos
  have hb := B.outer
  have hl : 0 < L := by unfold L; positivity
  have hs := size_pos B
  refine ⟨size B/L^2,by positivity,?_⟩
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  intro d hd
  have hp := hd.1
  have hk : d/L ∈ Ioo (0:ℝ) (1/2) :=
    ⟨by positivity,(div_lt_iff₀ hl).mpr (by unfold L; linarith [hd.2])⟩
  have hh : (B.a+B.b)*(d/L) ≤ d := by
    rw [← mul_div_assoc,div_le_iff₀ hl]
    unfold L
    nlinarith
  refine ⟨?_,by finiteness⟩
  rw [area,measureReal_def,Measure.restrict_apply measurableSet_ball,← measureReal_def,
    show size B/L^2*d^2=(d/L)^2*size B by rw [div_pow]; ring,← ball_area B (B.shrink (d/L) x) hk.1]
  exact measureReal_mono ((inner_ball B hx hk).trans (inter_subset_inter (ball_subset_ball hh) Subset.rfl))
    (measure_mono (inter_subset_left (s := ball x d) (t := Ω.region)) |>.trans_lt
      measure_ball_lt_top).ne

end Critical

end CNSAV.Domain
