import CNSAV.JetSelection
import CNSAV.WeakLimit

/-! Testing the Galerkin equation on one ambient field and passing the linear and quadratic forms to a simultaneous mass limit. -/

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

private theorem sum_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v a b : V} (t : V) (h : v= -a-b) : ⟪v,t⟫+⟪a,t⟫+⟪b,t⟫=0 := by
  rw [h,inner_sub_left,inner_neg_left]
  abel

/-- The physical load identity for the j=0 sample, obtained from
the actual mixed evolution. -/
theorem tested (w : ∀ n, MixedPath (L n) x) (n : ℕ) (s : ℝ) (z : Velocity Ω) :
    ⟪sample w 1 n s,z⟫+(L n).diffusion z (sample w 0 n s)+
      (L n).trilinear z (sample w 0 n s) (sample w 0 n s)=0 := by
  have hu : sample w 0 n s=((w n).velocity s : Velocity Ω) := by
    simp [sample]
  have hd : sample w 1 n s=((deriv (w n).velocity s : (L n).space.mass) : Velocity Ω) := by
    simp [sample]
  rw [hu,hd,← (L n).pair,Level.diffusion,Level.trilinear,(L n).fixed]
  exact sum_zero _ ((w n).flow.ode s).deriv

private theorem perturb {f g b : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝 s)) (hb : Tendsto b (along : Filter ℕ) (𝓝 0))
    (h : ∀ n, |f n-g n| ≤ b n) : Tendsto f (along : Filter ℕ) (𝓝 s) := by
  have he : Tendsto (fun n => f n-g n) (along : Filter ℕ) (𝓝 0) :=
    squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (h n)) hb
  simpa only [sub_add_cancel,zero_add] using he.add (hg.mono_left along_le)

variable (p : Refinement L) (hz : z ∈ core Ω Plane) (hf : z ∈ free Ω)
    (hy : y ∈ free Ω) {X : ℕ → Velocity Ω}
    (ht : Tendsto X (along : Filter ℕ) (𝓝 y))
include p hz hf hy ht

/-- The mass perturbation of the tested diffusion is controlled by
the projected Stokes image of the fixed smooth test. -/
theorem varying_diffusion :
    Tendsto (fun n => (L n).diffusion z (X n)) (along : Filter ℕ) (𝓝 ⟪-laplace Ω z,y⟫) := by
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp ht).mul_const (imageCost A*strongNorm z)
  rw [zero_mul] at h
  exact perturb (p.diffusion (solenoidal_density Ω) (trace_density Ω) hz hf hy) h
    fun n => (p.estimates n).linear (core_strong Ω hz) hf _ _

/-- The nonlinear limit uses the weak stress test and its uniform
Lipschitz estimate on bounded mass balls. No inverse factor is needed. -/
theorem varying_convection :
    Tendsto (fun n => (L n).trilinear z (X n) (X n)) (along : Filter ℕ)
      (𝓝 (weakLoad y y z)) := by
  have h := ((tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul (testCost A z)).mul
    (ht.norm.add_const ‖y‖)
  rw [mul_zero,zero_mul] at h
  exact perturb (p.first_load (solenoidal_density Ω) (trace_density Ω) hz hf hy) h
    fun n => (p.estimates n).quadratic (trace_density Ω) hz hf _ _

end GalerkinLimit

end CNSAV.Domain
