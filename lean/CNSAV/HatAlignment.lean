import CNSAV.HatVelocity
import CNSAV.TileCover
import CNSAV.OpenPolynomial

/-! Polynomial representatives on every open oriented tile when the hat knots are grid lines. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

variable {h : Hat} {u : Tile m}

/-- Parameter coordinate line passing through subdivision points. -/
def Aligned (m : ℕ) (t : ℝ) := ∃ n : ℕ, (m:ℝ)*t=n

/-- All three knot lines are present. -/
def Hat.fitted (h : Hat) (m : ℕ) := Aligned m h.a ∧ Aligned m h.b ∧ Aligned m h.c

/-- Both specified hats are fitted on every subdivision divisible by eight. -/
theorem hats_fitted (hm : 8 ∣ m) : horizontal.fitted m ∧ vertical.fitted m := by
  obtain ⟨k,rfl⟩ := hm
  have ha (i : ℕ) : Aligned (8*k) ((i:ℝ)/8) :=
    ⟨k*i,by push_cast; ring⟩
  simpa [horizontal,vertical,Hat.fitted] using
    And.intro (And.intro (ha 1) (And.intro (ha 3) (ha 6)))
      (And.intro (ha 2) (And.intro (ha 5) (ha 7)))

/-- An aligned coordinate has a strict sign relative to an entire
open triangle. -/
theorem Tile.coordinate_side (u : Tile m) (i : Fin 2) (ha : Aligned m a) :
    (∀ x ∈ interior u.triangle.cell, F.symm x i < a) ∨
    (∀ x ∈ interior u.triangle.cell, a < F.symm x i) := by
  obtain ⟨l,hl⟩ := Tile.grid_direction m i
  obtain ⟨n,hn⟩ := ha
  have he := u.separates l n
  simp only [hl,gridCoord_apply,← hn,mul_lt_mul_iff_right₀ u.scale_pos] at he
  exact he

/-- A fitted hat and its slope have a common affine description on
the whole open element. -/
theorem Hat.affine (hf : h.fitted m) (u : Tile m) (i : Fin 2) :
    ∃ a b : ℝ, ∀ x ∈ interior u.triangle.cell,
      h.value (F.symm x i)=a*F.symm x i+b ∧ h.slope (F.symm x i)=a := by
  rcases u.coordinate_side i hf.1 with hl|hl
  · exact ⟨0,0,fun x hx => by simpa using h.lower (hl x hx).le⟩
  rcases u.coordinate_side i hf.2.1 with hc|hc
  · refine ⟨(h.b-h.a)⁻¹,-h.a*(h.b-h.a)⁻¹,fun x hx => ?_⟩
    obtain ⟨h₀,h₁⟩ := h.rising (hl x hx) (hc x hx).le
    exact ⟨h₀.trans (by rw [div_eq_mul_inv]; ring),h₁⟩
  rcases u.coordinate_side i hf.2.2 with hr|hr
  · refine ⟨-(h.c-h.b)⁻¹,h.c*(h.c-h.b)⁻¹,fun x hx => ?_⟩
    obtain ⟨h₀,h₁⟩ := h.falling (hc x hx) (hr x hx).le
    exact ⟨h₀.trans (by rw [div_eq_mul_inv]; ring),h₁⟩
  exact ⟨0,0,fun x hx => by simpa using h.upper (hr x hx)⟩

/-- In physical coordinates the inverse parameter maps are affine. -/
theorem parameter_poly (j : Fin 2) (a b : ℝ) :
    FEM.Polynomial 1 (fun x => a*F.symm x j+b) :=
  ((FEM.Polynomial.linear ((EuclideanSpace.proj j).comp
    F.symm.toContinuousLinearMap)).scale a).add ((FEM.Polynomial.constant b).mono (by decide))

/-- The two gradient rows have degree one in physical coordinates. -/
theorem row_affine (hm : 8 ∣ m) (u : Tile m) (i : Fin 2) :
    ∃ p, FEM.Polynomial 1 p ∧ ∀ x ∈ interior u.triangle.cell, hatRow i (F.symm x)=p x := by
  have hp (j : Fin 2) : (knots j).fitted m := by
    unfold knots
    split
    · exact (hats_fitted hm).1
    · exact (hats_fitted hm).2
  obtain ⟨a,_,ha⟩ := Hat.affine (hp i) u i
  obtain ⟨b,c,hb⟩ := Hat.affine (hp (1-i)) u (1-i)
  exact ⟨_,(parameter_poly (1-i) b c).scale a,fun x hx => by
    rw [hatRow,(ha x hx).2,(hb x hx).1]⟩

/-- The piecewise gradient and hence also its clockwise turn are
affine on every fitted tile, in the physical variables. -/
theorem hat_velocity_degree (hm : 8 ∣ m) (u : Tile m) :
    OpenVector u.triangle 1 (turn hatGradient) := by
  obtain ⟨p,hp,he⟩ := row_affine hm u 0
  obtain ⟨q,hq,hf⟩ := row_affine hm u 1
  have hg (i : Fin 2) : FEM.Polynomial 1
      (fun x => F.symm (axis i) 0*p x+F.symm (axis i) 1*q x) :=
    (hp.scale _).add (hq.scale _)
  intro j
  fin_cases j
  · refine ⟨_,hg 1,?_⟩
    intro x ht
    simp [turn,hatGradient,hatAlong,he x ht,hf x ht]
  · refine ⟨_,(hg 0).scale (-1),?_⟩
    intro x ht
    simp [turn,hatGradient,hatAlong,he x ht,hf x ht]

end CNSAV.Experiment
