import CNSAV.JetContinuum
import CNSAV.SmallReference
import CNSAV.ProjectionLimit

/-! The selected trajectory attains exactly the fixed solenoidal mass datum. No time-derivative bound is integrated through zero. -/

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

variable (hx : x ∈ free Ω)
include p hx in
/-- At time zero the Galerkin samples are the mass projections of the
fixed datum. Their ordinary convergence determines the selected value. -/
theorem selected_zero (w : ∀ n, MixedPath (L n) x) : selected w 0 0=x := by
  have ht : Tendsto (fun n => sample w 0 n 0) (along : Filter ℕ) (𝓝 x) := by
    apply ((p.mass_limit (solenoidal_density Ω) hx).mono_left along_le).congr
    intro n
    simp only [sample,iteratedDeriv_zero,(w n).flow.initial]
    rfl
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_,ht⟩) ht

include a b m hx in
/-- A common initial mass neighborhood, chosen with the smooth-test
modulus before any level of the family. -/
theorem mass_near_zero (w : ∀ n, MixedPath (L n) x) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ s → ∀ n,
      ‖sample w 0 n s-(L n).lift x‖ ≤ 3*ε := by
  let c := FEM.modulus (fields (L 0).boundedness) (helm Ω) (core Ω Plane) A r B.b x ε
  let D := referenceCost (meshCost r A B.b) (‖x‖^2) c
  have ht : Tendsto (fun s => D*Real.sqrt s) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto (0:ℝ)).const_mul D
  filter_upwards [ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with s hs
  intro hp n
  have poly := a.polygon b (m n).mesh.exponent (L n).boundedness
  have sp := ((m n).mesh.fractional poly (L n).scheme (m n).pressure).toVelocityEstimates
  have gr := green (L n).boundedness (trace_density Ω) (a.one.trans b.lower)
  obtain ⟨z,hz⟩ := (m n).mesh.approximable poly (L n).scheme (m n).pressure
    (m n).tests gr (helm_fixed.mpr hx) ε hε
  have h₁ := hz.initial_mass sp (w n).flow (projected_budget (L n).space.mass.subtypeₗᵢ x)
    hp hε (le_of_lt hs)
  simp only [sample,iteratedDeriv_zero]
  change ‖(w n).velocity s-(L n).projectTo x‖ ≤ 3*ε
  apply (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
  rw [norm_sub_rev z]
  exact (add_le_add h₁ hz.approx).trans (by linarith)

end GalerkinLimit

end CNSAV.Domain
