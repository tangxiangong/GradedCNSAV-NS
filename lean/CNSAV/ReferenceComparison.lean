import CNSAV.SampleAccuracy
import CNSAV.MeasuredDifference

/-! The two actual overlap measurements for the eightfold and sixteenfold reference solves. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {c : TimeChoice} {D : ℝ}
    {i m : ℕ}
variable {a H : ℝ} {L : ℕ}

/-- One grading constant adequate for all three solves of the
midpoint experiment, fixed independently of the number of intervals. -/
noncomputable def referenceGrade (G T α : ℝ) :=
  max G (max (subBound G T α 8) (subBound G T α 16))

/-- The stage versus reference coefficient, based on the parent step. -/
noncomputable def stageCost (T a : ℝ) (c : TimeChoice) :=
  Real.sqrt (T-a)*(|c.rates.midpoint| *a^(-(5/2:ℝ))+sampleCost a c 8)

/-- The change under reference refinement, also on the parent scale. -/
noncomputable def changeCost (T a : ℝ) (c : TimeChoice) :=
  Real.sqrt (T-a)*(sampleCost a c 8+sampleCost a c 4)

/-- The quantities called G and R in the experiment. All three
curves use the same spatial level. No precision or convergence
of either reference solve is assumed. -/
theorem Level.RatesAt.reference_errors (h : l.RatesAt x f T α (referenceGrade G T α) d c ε D)
    (b : l.Algorithm T x) (w : MixedPath l x) (z : PredictedRun l g x d)
    (y : Subrun l g 16 x d) (v : Subrun l g 8 x d) (small : g.size ≤ c.step)
    (ha : 0 < a) (ha' : a ≤ T) :
    l.measured g a (stageValue (cutoff g.N g.t d) g.t z.U) (y.sample (L := 8)) ≤
        stageCost T a c*g.size^2 ∧
      l.measured g a (y.sample (L := 8)) (v.sample (L := 4)) ≤
        changeCost T a c*g.size^2 := by
  have h₁ : G ≤ referenceGrade G T α := le_max_left _ _
  have h₂ : subBound G T α (2*4) ≤ referenceGrade G T α :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : subBound G T α (2*8) ≤ referenceGrade G T α :=
    (le_max_right _ _).trans (le_max_right _ _)
  have pos (L : ℕ) : 0 ≤ sampleCost a c L := by unfold sampleCost; positivity
  have hz (i : ℕ) := z.stage_accuracy h h₁ w small ha (i := i)
  have hy (i : ℕ) := y.accuracy (L := 8) (by decide) b h h₃ w small ha (i := i)
  have hv (i : ℕ) := v.accuracy (L := 4) (by decide) b h h₂ w small ha (i := i)
  exact ⟨l.difference g ha ha' _ _ (midAt g.t w.velocity)
      (by positivity : 0 ≤ |c.rates.midpoint| *a^(-(5/2:ℝ))) (pos 8) hz hy,
    l.difference g ha ha' _ _ (midAt g.t w.velocity) (pos 8) (pos 4) hy hv⟩

end CNSAV.Domain
