import CNSAV.ExperimentErrors
import CNSAV.ScalarLimit

/-! Independent refinement of the actual dyadic triangulations and normalized trial schedules. -/

namespace CNSAV.Experiment
open FEM Domain Set Filter Paper Paper.Partition
open scoped RealInnerProductSpace Topology

variable {A α d p : ℝ} {k m n i : ℕ} {e : Element} {l : Level box A e}
variable {G ε : ℝ} {f : ℝ → Velocity box} {c : TimeChoice} {z : Datum}
    {D : Ioo (0:ℝ) (1/2) → SpatialChoice} {g s : Schedule 1 α G}
variable {h : FittedStudy l k z f α G d c D} {a : Assembly l} {r : Rules (dyadic k) z.order}
    {N j L : ℕ} {t : ℕ → ℝ}

/-- Dyadic spatial diameters tend to zero independently of the
choice of time partition. -/
theorem dyadic_limit : Tendsto (fun k : ℕ => Tile.size (2^k)) atTop (𝓝 0) :=
  Tile.size_limit.comp (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))

/-- Independent space and time refinement for the finite forms with
the actual load vector. All arrays chosen from the assembled systems
converge for any allowed quadrature rules. Uniform stability is
proved for this tiling before the two refinement sequences are chosen. -/
def RefinementConclusion (z : Datum) (d : ℝ) (u : Exponent p α)
    (e : Element) (K : ℕ → ℕ) : Prop :=
  ∃ (f : ℝ → Velocity box) (A : ℝ) (c : TimeChoice)
    (D : Ioo (0:ℝ) (1/2) → SpatialChoice) (L : ℕ → Level box A e)
    (h : ∀ i, FittedStudy (L i) (K i) z f α (factor p^3) d c D),
    PhysicalSolution z.velocity 1 f ∧
      ∀ (a : ∀ i, Assembly (L i)) (r : ∀ i, Rules (dyadic (K i)) z.order)
        (m : ℕ → ℕ), Tendsto m atTop atTop →
        Nonempty (∀ i, MainArrays (h i) (a i) (r i) (u.schedule (m i))) ∧
        ∀ y : ∀ i, MainArrays (h i) (a i) (r i) (u.schedule (m i)),
        (∀ s : ℝ, 0 < s → ∀ t : ℝ, Tendsto (fun i =>
          ((y i).mainRun (u.schedule (m i))).maxError f s t) atTop (𝓝 0)) ∧
          Tendsto (fun i => (y i).S (m i+3)) atTop (𝓝 (Real.exp (-1)))

/-- Use independent spatial and temporal refinements in the measured
systems. No relation between their rates of growth is imposed. -/
theorem Calculation.refine {u : Exponent p α} (h : Calculation z d u)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (hk : ∀ i, 3 ≤ K i) :
    RefinementConclusion z d u e K := by
  obtain ⟨f,A,c,D,_,hf,_,h⟩ := h
  choose L b good using fun i => h e (K i) (hk i)
  refine ⟨f,A,c,D,L,b,hf,?_⟩
  intro a r m hm
  refine ⟨⟨fun i => Classical.choice (good i (a i) (r i) (m i)).runs.1⟩,?_⟩
  intro y
  let w := fun i => Classical.choice (b i).mixed
  let v := fun i => (y i).mainRun (u.schedule (m i))
  have he := fun i => (b i).estimates _ quarter_order
  have eq : (fun i => (L i).size)=(fun i => Tile.size (2^(K i))) :=
    funext fun i => (b i).data.mesh.1
  have ht : Tendsto (fun i => (u.schedule (m i)).size) atTop (𝓝 0) := u.small.comp hm
  refine ⟨fun _ hs t => positive_limit he w v quarter_order.2 hs t
    (by rw [eq]; exact dyadic_limit.comp hK) ht,?_⟩
  have hh := predicted_terminal_limit he w v ht
  rw [exactSAV,div_one,mul_one] at hh
  exact hh

/-- Convergence of the trial arrays with only the classical inputs
used for the article on the square. -/
theorem article_refinement (lit : ArticleInputs box)
    (z : Datum) (hd : d ∈ Ioo (0:ℝ) 1) (u : Exponent p α)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (hk : ∀ i, 3 ≤ K i) :
    RefinementConclusion z d u e K :=
  (article_calculation lit z hd u).refine K hK hk

/-- Trial-array convergence with the three independently reduced
background statements on the square. -/
theorem refinement (lit : Literature box)
    (z : Datum) (hd : d ∈ Ioo (0:ℝ) 1) (u : Exponent p α)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (hk : ∀ i, 3 ≤ K i) :
    RefinementConclusion z d u e K :=
  (calculation lit z hd u).refine K hK hk

end CNSAV.Experiment
