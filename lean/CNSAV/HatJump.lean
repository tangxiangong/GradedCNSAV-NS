import CNSAV.KnotSides
import CNSAV.HatAlignment

/-! Compact support and all six tangential jumps of the prescribed background velocity. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

/-- The stream is compactly supported away from the boundary of
the physical parallelogram. -/
theorem hat_support : HasCompactSupport hatStream ∧ tsupport hatStream ⊆ box.region := by
  let K := {x : Plane | F.symm x 0 ∈ Icc horizontal.a horizontal.c ∧
    F.symm x 1 ∈ Icc vertical.a vertical.c}
  have hc (i : Fin 2) : Continuous (fun z => F.symm z i) :=
    (EuclideanSpace.proj i).continuous.comp F.symm.continuous
  have hk : IsClosed K := (isClosed_Icc.preimage (hc 0)).inter (isClosed_Icc.preimage (hc 1))
  have ht : tsupport hatStream ⊆ K := by
    apply closure_minimal _ hk
    intro x hx
    have h (g : Hat) (s : ℝ) (hs : g.value s ≠ 0) : s ∈ Icc g.a g.c :=
      ⟨le_of_not_gt (fun he => hs (g.lower he.le).1),
        le_of_not_gt (fun he => hs (g.upper he).1)⟩
    exact ⟨h _ _ (left_ne_zero_of_mul hx),h _ _ (right_ne_zero_of_mul hx)⟩
  have hi : tsupport hatStream ⊆ box.region := by
    intro x hx
    rw [parameter_mem,square_open]
    obtain ⟨h₀,h₁⟩ := ht hx
    exact ⟨⟨horizontal.left.trans_le h₀.1,h₀.2.trans_lt horizontal.right⟩,
      vertical.left.trans_le h₁.1,h₁.2.trans_lt vertical.right⟩
  exact ⟨Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_tsupport _,box.bounded.subset hi⟩,hi⟩

/-- Unrestricted two-dimensional parameter derivatives followed by
the clockwise turn in the physical coordinates. -/
theorem hat_formula (x y : ℝ) :
    turn hatGradient (F !₂[x,y])=
      !₂[(-40*(horizontal.slope x*vertical.value y)+
            200*(vertical.slope y*horizontal.value x))/752,
        -(100*(horizontal.slope x*vertical.value y)-
            30*(vertical.slope y*horizontal.value x))/752] := by
  ext i
  fin_cases i <;> simp [turn,hatGradient,hatAlong,hatRow,knots,F_inverse,axis] <;> ring

/-- The slope in either parameter direction contributes exclusively
in the other physical tangent direction, with the inverse Jacobian. -/
theorem tangent_components (s t : ℝ) :
    turn hatGradient (F !₂[s,t])=
      (-(25/752)*vertical.value t*horizontal.slope s) • F (axis 1)+
      (25/752*horizontal.value s*vertical.slope t) • F (axis 0) := by
  rw [hat_formula]
  ext i
  fin_cases i <;> simp [F_apply,axis] <;> ring

/-- The prescribed curl, its compact stream, all interior line
jumps and their alignment with the fitted meshes. -/
structure HatData : Prop where
  /-- Both the scalar function and the given velocity representative. -/
  curl : StreamDatum box.region hatStream (turn hatGradient) hatVelocity
  /-- The support stays inside the open physical domain. -/
  support : HasCompactSupport hatStream ∧ tsupport hatStream ⊆ box.region
  /-- Jumps across the three constant first-coordinate lines. -/
  alongSecond : ∀ r, horizontal.knot r → ∀ t ∈ Ioo vertical.a vertical.c,
    F !₂[r,t] ∈ box.region ∧
      Tangential (fun s => turn hatGradient (F !₂[s,t])) r (F (axis 1))
  /-- Jumps across the three constant second-coordinate lines. -/
  alongFirst : ∀ r, vertical.knot r → ∀ t ∈ Ioo horizontal.a horizontal.c,
    F !₂[t,r] ∈ box.region ∧
      Tangential (fun s => turn hatGradient (F !₂[t,s])) r (F (axis 0))
  /-- Both sets of breakpoints lie on the mesh. -/
  alignment : ∀ m, 8 ∣ m → horizontal.fitted m ∧ vertical.fitted m

/-- The actual initial mass datum has unequal one-sided traces
parallel to every knot line on the open support of the other factor. -/
theorem hat_jump : HatData := by
  refine ⟨hat_exists.choose_spec,hat_support,?_,?_,fun _ => hats_fitted⟩
  · intro r hr t ht
    refine ⟨(box_mem _).mpr ⟨horizontal.inside hr,
      ⟨vertical.left.trans ht.1,ht.2.trans vertical.right⟩⟩,?_⟩
    simp only [tangent_components]
    have hc : Continuous (fun s => (25/752*horizontal.value s*vertical.slope t) • F (axis 0)) :=
      ((continuous_const.mul horizontal.continuous).mul continuous_const).smul continuous_const
    exact horizontal.tangential hr hc
      (mul_ne_zero (by norm_num) (vertical.positive ht).ne') (F.map_ne_zero_iff.mpr (by simp [axis]))
  · intro r hr t ht
    refine ⟨(box_mem _).mpr ⟨⟨horizontal.left.trans ht.1,ht.2.trans horizontal.right⟩,
      vertical.inside hr⟩,?_⟩
    have he (s : ℝ) : turn hatGradient (F !₂[t,s])=
        (25/752*horizontal.value t*vertical.slope s) • F (axis 0)+
        (-(25/752)*vertical.value s*horizontal.slope t) • F (axis 1) :=
      (tangent_components t s).trans (add_comm _ _)
    simp only [he]
    have hc : Continuous (fun s => (-(25/752)*vertical.value s*horizontal.slope t) • F (axis 1)) :=
      ((continuous_const.mul vertical.continuous).mul continuous_const).smul continuous_const
    exact vertical.tangential hr hc
      (mul_ne_zero (by norm_num) (horizontal.positive ht).ne') (F.map_ne_zero_iff.mpr (by simp [axis]))

end CNSAV.Experiment
