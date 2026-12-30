import CNSAV.JetContinuum
import CNSAV.VaryingMomentum

/-! The Navier–Stokes equation for the selected limit at each positive time. Smooth solenoidal testing suffices by the strong spatial regularity. -/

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

include a b p m

/-- The tested equation passes to the limit with both jets on the same filter. -/
theorem selected_test (w : ∀ n, MixedPath (L n) x) (ht : 0 < t)
    (hz : z ∈ core Ω Plane) (hf : z ∈ free Ω) :
    ⟪selected w 1 t,z⟫+⟪-laplace Ω z,selected w 0 t⟫+
      weakLoad (selected w 0 t) (selected w 0 t) z=0 := by
  have h₀ := (select_jet a b p m w 0 ht).1
  have h₁ := (select_jet a b p m w 1 ht).1
  have hy := (selected_regular a b p m w 0 ht).1.2
  have he := ((h₁.inner (𝕜 := ℝ) (tendsto_const_nhds (x := z))).add
    (varying_diffusion p hz hf hy h₀)).add (varying_convection p hz hf hy h₀)
  exact tendsto_nhds_unique he (tendsto_const_nhds.congr fun n => (tested w n t z).symm)

/-- After transferring the Laplacian, the residual acts continuously on
the mass space. Extend it from the compactly supported core before
returning to the no-slip variational form. -/
theorem selected_equation (w : ∀ n, MixedPath (L n) x) (ht : 0 < t)
    (v : Velocity Ω) (hv : v ∈ dir Ω) (hp : divergence Ω v=0) :
    ⟪selected w 1 t,v⟫+⟪grad Ω (selected w 0 t),grad Ω v⟫+
      ⟪advect Ω (selected w 0 t) (selected w 0 t),v⟫=0 := by
  let y := selected w 0 t
  have hy := (selected_regular a b p m w 0 ht).1
  have hd := trace_density Ω
  have hc : IsClosed {z | ⟪selected w 1 t,z⟫+⟪-laplace Ω y,z⟫+⟪advect Ω y y,z⟫=0} :=
    isClosed_eq (by fun_prop) continuous_const
  rw [laplace_parts hd hy.1 hv]
  refine closure_minimal ?_ hc (closure_free (solenoidal_density Ω) (dir_free hd hv hp))
  rintro z ⟨hz,hf⟩
  have he := selected_test a b p m w ht hz hf
  have hs := core_strong Ω hz
  rw [← laplace_parts hd hs hy.1.1,real_inner_comm _ (grad Ω z),
    laplace_parts hd hy.1 hs.1,
    ← advect_weak hd ((L 0).boundedness hy.1) hy.2 hy.1.1 hs.1 (core_gradient hz)] at he
  exact he

end GalerkinLimit

end CNSAV.Domain
