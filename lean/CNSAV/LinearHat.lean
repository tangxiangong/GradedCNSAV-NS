import CNSAV.Parallelogram

/-! Compact one-dimensional hats and their piecewise constant slopes, including all breakpoints. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {d : ℝ} {p q : ℝ → ℝ}

/-- Ordered interior knots of a unit-height hat. -/
structure Hat where
  /-- Left endpoint. -/
  a : ℝ
  /-- Peak location. -/
  b : ℝ
  /-- Right endpoint. -/
  c : ℝ
  /-- Positive distance to the left boundary. -/
  left : 0 < a
  /-- The increasing interval is nondegenerate. -/
  up : a < b
  /-- The decreasing interval is nondegenerate. -/
  down : b < c
  /-- Positive distance to the right boundary. -/
  right : c < 1

namespace Hat
variable (h : Hat)

/-- Piecewise affine function, including its value one at the peak. -/
noncomputable def value (h : Hat) (t : ℝ) :=
  (Ioc h.a h.b).indicator (fun x => (x-h.a)/(h.b-h.a)) t+
  (Ioc h.b h.c).indicator (fun x => (h.c-x)/(h.c-h.b)) t

/-- The two constant slopes. The representative uses left limits
at the knots and the weak derivative is independent of this choice. -/
noncomputable def slope (h : Hat) (t : ℝ) :=
  (Ioc h.a h.b).indicator (fun _ => (h.b-h.a)⁻¹) t+
  (Ioc h.b h.c).indicator (fun _ => -(h.c-h.b)⁻¹) t

/-- Both fields vanish through the left endpoint. -/
theorem lower (ht : t ≤ h.a) : h.value t=0 ∧ h.slope t=0 := by
  simp [value,slope,indicator,not_lt.mpr ht,not_lt.mpr (ht.trans h.up.le)]

/-- Both representatives on the increasing piece. -/
theorem rising (ha : h.a < t) (hb : t ≤ h.b) :
    h.value t=(t-h.a)/(h.b-h.a) ∧ h.slope t=(h.b-h.a)⁻¹ := by
  simp [value,slope,indicator,ha,hb,not_lt.mpr hb]

/-- Both representatives on the decreasing piece. -/
theorem falling (hb : h.b < t) (hc : t ≤ h.c) :
    h.value t=(h.c-t)/(h.c-h.b) ∧ h.slope t= -(h.c-h.b)⁻¹ := by
  simp [value,slope,indicator,hb,hc,not_le.mpr hb]

/-- Both fields vanish strictly to the right of the support. -/
theorem upper (ht : h.c < t) : h.value t=0 ∧ h.slope t=0 := by
  simp [value,slope,indicator,not_le.mpr ht,not_le.mpr (h.down.trans ht)]

/-- Continuity also at the three knots. -/
theorem continuous : Continuous h.value := by
  have h₀ : Continuous (fun t => if t ≤ h.c then (h.c-t)/(h.c-h.b) else 0) :=
    continuous_if_le continuous_id continuous_const (by fun_prop) continuousOn_const
      (fun _ he => by change _=h.c at he; simp [he])
  have h₁ : Continuous (fun t => if t ≤ h.b then (t-h.a)/(h.b-h.a) else
      if t ≤ h.c then (h.c-t)/(h.c-h.b) else 0) := by
    refine continuous_if_le continuous_id continuous_const (by fun_prop) h₀.continuousOn ?_
    intro t he
    change t=h.b at he
    rw [he,if_pos h.down.le,div_self (sub_pos.mpr h.up).ne',div_self (sub_pos.mpr h.down).ne']
  refine (continuous_if_le continuous_id (continuous_const (y := h.a))
    (continuousOn_const (c := (0:ℝ))) h₁.continuousOn ?_).congr ?_
  · intro t he
    change t=h.a at he
    simp [he,h.up.le]
  · intro t
    change (if t ≤ h.a then 0 else _)=_
    split_ifs with ha hb hc
    · exact (h.lower ha).1.symm
    · exact (h.rising (not_le.mp ha) hb).1.symm
    · exact (h.falling (not_le.mp hb) hc).1.symm
    · exact (h.upper (not_le.mp hc)).1.symm

/-- Measurability of the discontinuous slope representative. -/
theorem measurable : Measurable h.slope :=
  (measurable_const.indicator measurableSet_Ioc).add
    (measurable_const.indicator measurableSet_Ioc)

/-- A uniform bound for the slope on the entire line. -/
theorem slope_bound (t : ℝ) :
    ‖h.slope t‖ ≤ ‖(h.b-h.a)⁻¹‖+‖(h.c-h.b)⁻¹‖ := by
  apply (norm_add_le _ _).trans
  apply add_le_add (norm_indicator_le_norm_self _ _)
  exact (norm_indicator_le_norm_self _ _).trans_eq (norm_neg _)

end Hat

/-- Horizontal parameters in the first datum. -/
noncomputable def horizontal : Hat :=
  ⟨1/8,3/8,6/8,by norm_num,by norm_num,by norm_num,by norm_num⟩

/-- Vertical parameters in the first datum. -/
noncomputable def vertical : Hat :=
  ⟨2/8,5/8,7/8,by norm_num,by norm_num,by norm_num,by norm_num⟩

end CNSAV.Experiment
