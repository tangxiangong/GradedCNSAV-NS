import CNSAV.UniformRefinement
import CNSAV.SelectedSolution

/-! Construction of the continuous Navier–Stokes flow from the same finite element analysis used for the time and space error bounds. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
namespace GalerkinLimit
variable {L : ℕ → Level Ω A e} {w : ∀ n, MixedPath (L n) x}
    {j n : ℕ} {s t u v : ℝ} {y z : Velocity Ω} {U : ℕ → ℝ → Velocity Ω}
variable (a : ClassicalEstimates Ω κ r C) (b : FamilyBounds B κ β C M A)
    (p : Refinement L) (m : ∀ n, (L n).Analysis K r)

include a b p m in
/-- The ordinary time derivatives retain the strong domain and the
weighted estimates of the simultaneous limits, including at T. -/
theorem regular (w : ∀ n, MixedPath (L n) x) (T : ℝ) :
    RegularTrajectory T (selected w 0) := by
  intro j
  refine ⟨max 1 (A*Flow.pointCap j (meshCost r A B.b) (‖x‖^2)),lt_of_lt_of_le
    zero_lt_one (le_max_left _ _),?_⟩
  intro s hs
  have he : iteratedDeriv j (selected w 0) =ᶠ[𝓝 s] selected w j := by
    filter_upwards [lt_mem_nhds hs.1] with t ht using jets a b p m w j ht
  rw [jets a b p m w (j+1) hs.1,jets a b p m w j hs.1]
  have h := selected_regular a b p m w j hs.1
  exact ⟨(selected_derivative a b p m w j hs.1).congr_of_eventuallyEq he,h.1,
    h.2.trans (le_max_right _ _)⟩

end GalerkinLimit

/-- No evolution theorem is assumed. Choose a certified auxiliary
mixed refinement of the given polygon and pass to its simultaneous
limit. The resulting trajectory is independent of the observation horizon. -/
theorem Literature.equation (lit : Literature Ω) : ContinuousTheory Ω := by
  obtain ⟨κ,β,ha,hb,fam,_⟩ := mixed_refinement Ω
  let q := fam .mini
  obtain ⟨B,C,M,A,K,a,b,ref,hs,sol⟩ := Literature.prepare lit.classical ha hb quarter_order
  choose L onMesh _inf m using fun i =>
    a.level b quarter_order hb sol hs ref (q.mesh i) (q.stable i)
  have eq : (fun i => (L i).size)=q.size := funext fun i => (onMesh i).1
  have p : Refinement L := ⟨by rw [eq]; exact q.small,
    fun i => a.test_bounds b quarter_order (m i)⟩
  intro x hx
  let w := fun n => Classical.choice ((L n).mixed_path x)
  exact ⟨GalerkinLimit.selected w 0,fun T _ =>
    ⟨GalerkinLimit.solution a b p m hx w T,GalerkinLimit.regular a b p m w T⟩⟩

/-- The closed collection of classical results can itself be reduced
to the two elliptic shifts and the smooth scalar product rule. This
instantiation is separate from the article's conditional proofs. -/
theorem Literature.article (lit : Literature Ω) : ArticleInputs Ω :=
  ⟨lit.classical,lit.equation⟩

end CNSAV.Domain
