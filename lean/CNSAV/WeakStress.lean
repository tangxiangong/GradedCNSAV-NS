import CNSAV.ProjectionLimit
import CNSAV.TensorWeakStar

/-! The two limits in the manuscript's unpredicted first-step argument, with a weak-star test in the actual dual space. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
open Paper
variable {e : Element} {l : Level Ω A e} {L : ℕ → Level Ω A e}
variable (p : Refinement L) (d : TestDense (helm Ω) (core Ω Plane))
    (hz : z ∈ core Ω Plane) (hp : z ∈ free Ω)
include p

/-- Strong L¹ convergence of the outer product of the transported
velocity and the doubly projected advector, with arbitrary strongly convergent
sequences allowed in the two input slots. -/
theorem Refinement.stress_limit (d : TestDense (helm Ω) (core Ω Plane))
    (hx : x ∈ free Ω) (hy : y ∈ free Ω) {X Y : ℕ → Velocity Ω}
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun i => tensorMass Ω ((L i).lift (Y i)) ((L i).flux ((L i).lift (X i))))
      atTop (𝓝 (tensorMass Ω y x)) := by
  have hh := varying_test (fun i => (L i).contractions.1) (p.mass_limit d hx) hX
  have ha := varying_test (fun i => (L i).contractions.2) (p.rt_limit d hx) hh
  have ht := varying_test (fun i => (L i).contractions.1) (p.mass_limit d hy) hY
  exact tensorMass_limit ht ha

include hz hp

/-- Weak-star convergence of the actual projected test gradients
in the dual of L¹. -/
theorem Refinement.weak_star :
    Tendsto (fun i => tensorDual (grad Ω ((L i).lift z)))
      atTop (𝓝 (tensorDual (grad Ω z))) :=
  tensor_weak_star (core_gradient hz) (fun i => (p.estimates i).gradient _ hz hp)
    (p.project (core_strong Ω hz) hp).2

include d

/-- Double limit after integration by parts. The fields at level i
may be only discretely divergence-free. The limits are continuously
solenoidal. In particular the two sequences may be constant at u₀. -/
theorem Refinement.load_limit (hd : TraceDensity Ω) (hx : x ∈ free Ω) (hy : y ∈ free Ω)
    {X Y : ℕ → Velocity Ω} (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun i => (L i).trilinear z (X i) (Y i)) atTop (𝓝 (weakLoad x y z)) := by
  have he (i : ℕ) : (L i).trilinear z (X i) (Y i)=
      -tensorFunctional (grad Ω ((L i).lift z))
        (tensorMass Ω ((L i).lift (Y i)) ((L i).flux ((L i).lift (X i)))) := by
    rw [(p.estimates i).transport hd hz hp]
    exact weakLoad_tensor ((p.estimates i).gradient _ hz hp).1 _ _
  simp_rw [he]
  rw [weakLoad_tensor (core_gradient hz)]
  exact (tensor_pair_limit (fun i => (p.estimates i).gradient _ hz hp)
    (p.weak_star hz hp) (p.stress_limit d hx hy hX hY)).neg

end CNSAV.Domain
