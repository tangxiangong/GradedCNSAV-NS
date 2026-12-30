import CNSAV.ComputedArrays

/-! The trial errors against physical and computed references for solutions of the assembled equations. -/

namespace CNSAV.Experiment
open FEM Domain Set Filter Paper Paper.Partition
open scoped RealInnerProductSpace Topology

variable {A α d p : ℝ} {k m n i : ℕ} {e : Element} {l : Level box A e}
variable {G ε : ℝ} {f : ℝ → Velocity box} {c : TimeChoice} {z : Datum}
    {D : Ioo (0:ℝ) (1/2) → SpatialChoice} {g s : Schedule 1 α G}
variable {h : FittedStudy l k z f α G d c D} {a : Assembly l} {r : Rules (dyadic k) z.order}
    {N j L : ℕ} {t : ℕ → ℝ}

/-- Well-posedness without a time restriction and measurements
when the original maximum step is sufficiently small. -/
structure Measurements (h : FittedStudy l k z f α G d c D)
    (a : Assembly l) (r : Rules (dyadic k) z.order) (g : Schedule 1 α G) : Prop where
  /-- All three systems use the same spatial assembly. -/
  runs : Nonempty (MainArrays h a r g) ∧ ∀ L : ℕ, 0 < L → Nonempty (FineArrays h a r g L)
  /-- Every assembled trajectory satisfies all eight estimates. -/
  rates : ∀ (v : MainArrays h a r g) (w : MixedPath l z.velocity),
    g.size ≤ c.step → ∀ ε : Ioo (0:ℝ) (1/2),
      Rates l.space.identify l.space.mass.subtypeₗᵢ g.N (cutoff g.N g.t d) g.t (1/1)
        v.U v.S w.velocity f l.size ε c.rates ((D ε).bound ε 1)
  /-- Absolute terminal scalar error. -/
  scalar : ∀ v : MainArrays h a r g, g.size ≤ c.step →
    |v.S (g.N+2)-Real.exp (-1)| ≤ |c.rates.scalar| *g.size^2
  /-- Velocity and gradient differences with respect to another
  time grid on the same level. -/
  terminal : ∀ (v : MainArrays h a r g) (s : Schedule 1 α G) (u : MainArrays h a r s),
    g.size ≤ c.step → s.size ≤ c.step →
      let E := v.U (g.N+2)-u.U (s.N+2)
      ‖E‖ ≤ |c.rates.mass| *(g.size^2+s.size^2) ∧
        ‖grad box (E : Velocity box)‖ ≤ |c.rates.gradient| *(g.size^2+s.size^2)
  /-- Exact overlap norms used for midpoint diagnostics. -/
  gradients : ∀ (u : MainArrays h a r g) (y : FineArrays h a r g 16) (v : FineArrays h a r g 8),
    g.size ≤ c.step →
    l.measured g (1/8) (stageValue (cutoff g.N g.t d) g.t u.U) (y.U ∘ sampleIndex 8) ≤
      stageCost 1 (1/8) c*g.size^2 ∧
    l.measured g (1/8) (y.U ∘ sampleIndex 8) (v.U ∘ sampleIndex 4) ≤
      changeCost 1 (1/8) c*g.size^2

/-- Direct application of the original theorem to all the reported
error functionals involving time refinement, including both
independently computed substep references. -/
theorem FittedStudy.measurements (h : FittedStudy l k z f α G d c D)
    (a : Assembly l) (r : Rules (dyadic k) z.order) (g : Schedule 1 α G) :
    Measurements h a r g := by
  obtain ⟨w⟩ := h.mixed
  have b := h.estimates _ quarter_order
  exact ⟨h.arrays a r g,
    fun v w ht ε => (h.estimates ε ε.prop).fully g w (v.mainRun g) ht,
    fun v ht => (b.terminal w (v.mainRun g) ht).2.2,
    fun v s u ht hs => b.time_difference w (v.mainRun g) ht (u.mainRun s) hs,
    fun u y v ht => h.midpoint g (u.mainRun g) (y.fineRun g 16) (v.fineRun g 8) ht⟩

/-- One time-resolution threshold works for every spatial level, both
pairs and the two fixed subdivisions. The precise real-arithmetic
computed solutions are the objects in the estimates. The common
inf-sup constant is supplied by the actual dyadic triangulation. -/
def Calculation (z : Datum) (d : ℝ) (u : Exponent p α) : Prop :=
  ∃ (f : ℝ → Velocity box) (A : ℝ) (c : TimeChoice)
    (D : Ioo (0:ℝ) (1/2) → SpatialChoice) (M : ℕ),
    PhysicalSolution z.velocity 1 f ∧ (∀ n ≥ M, (u.schedule n).size ≤ c.step) ∧
    ∀ (e : Element) (k : ℕ), 3 ≤ k →
      ∃ (l : Level box A e) (h : FittedStudy l k z f α (factor p^3) d c D),
        ∀ (a : Assembly l) (r : Rules (dyadic k) z.order) (n : ℕ),
          Measurements h a r (u.schedule n)

/-- Extract the common start index for the original schedules and
apply the exact measurement equations to every admissible assembly. -/
theorem FittedConclusion.measure (h : FittedConclusion z p α d) (u : Exponent p α) :
    Calculation z d u := by
  obtain ⟨f,A,c,D,hf,all⟩ := h
  obtain ⟨M,hm⟩ := eventually_atTop.1 (u.small.eventually (gt_mem_nhds c.positive))
  refine ⟨f,A,c,D,M,hf,fun n hn => (hm n hn).le,?_⟩
  intro e k hk
  obtain ⟨l,r⟩ := all e k hk
  exact ⟨l,r,fun a q n => r.measurements a q (u.schedule n)⟩

/-- The error functionals of the reported trials, under the same
background statements as the analytic theorem. -/
theorem article_calculation (lit : ArticleInputs box)
    (z : Datum) (hd : d ∈ Ioo (0:ℝ) 1) (u : Exponent p α) :
    Calculation z d u :=
  (article_study lit z hd u).measure u

/-- Verify the trial calculations with the independently reduced inputs. -/
theorem calculation (lit : Literature box)
    (z : Datum) (hd : d ∈ Ioo (0:ℝ) 1) (u : Exponent p α) :
    Calculation z d u :=
  (fitted_study lit z hd u).measure u

end CNSAV.Experiment
