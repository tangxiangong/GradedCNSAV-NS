import CNSAV.SpatialRate
import CNSAV.UniformMesh

/-! Joint spatial and temporal conclusions in the physical mass space.
Both errors are proved from their respective evolution equations. -/

namespace CNSAV.Paper
open Spatial Set Partition
open scoped RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {K P D : W →L[ℝ] W} {T C h ε A R p α G τ d : ℝ} {X : Fields W}
    {x : W} {u : ℝ → W} {m : ℝ → ℝ}
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    {J : H ≃L[ℝ] V} {B : V →L[ℝ] V →L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
    {Z : Seminorm ℝ V} {Y F : V →ₗ[ℝ] V} {w : ℝ → V}
    {N : ℕ} {t : ℕ → ℝ} {U O : ℕ → V} {S : ℕ → ℝ}

/-- The complete list of conclusions, keeping the constants of the
purely temporal estimates independent of the spatial loss ε. -/
structure Rates (J : H ≃L[ℝ] V) (ι : V →ₗᵢ[ℝ] W) (N cut : ℕ) (t : ℕ → ℝ)
    (γ : ℝ) (U : ℕ → V) (S : ℕ → ℝ) (w : ℝ → V) (u : ℝ → W)
    (h ε : ℝ) (c : TimeConstants) (C : ℝ) : Prop extends TimeRates J N cut t γ U S w c where
  /-- Total nodal mass error relative to the exact velocity. -/
  total : ∀ i, 1 ≤ i → i ≤ N+2 →
    ‖ι (U i)-u (t i)‖ ≤ C*h^(2-2*ε)*(t i)^(-1+ε)+c.mass*(k t i)^2*(t i)^(-(2:ℝ))

/-- Assemble all the conclusions of the main theorem. There is no
spatial evolution error hypothesis. Both initial projections refer
to the same fixed ambient datum. -/
theorem combined_rates (r : Partition N t τ α G T) (hd : 0 < d) (hdT : d < T)
    (f : Exact X K P x T R u) (e : FieldEstimates X P ε C)
    (hR : 0 < R) (he : 0 < ε) (he' : ε < 1/2) (hh : 0 < h)
    (st : ContinuousStokes X K P C) (flux : Flux X P D)
    (a : Realization X D ι J B Z) (sp : Fractional J B Z Y F p A)
    (pc : ∀ v, ‖v‖ ≤ A*‖J.symm v‖)
    (stationary : ‖K-discrete J ι‖ ≤ C*h^2)
    (approx : ∀ v ∈ X.reg, P v=v → ‖v-D v‖ ≤ C*h^2*X.hess v)
    (app : Approximable J B Z Y (project ι x) m)
    (g : Flow J B (project ι x) w)
    (sol : WeightedTrajectory (N+2) (cutoff N t d) t 1 (1/T) (project ι x) J B U O S) :
    let c := timeChoice r.grading.grid (1/T) m sp.one (sq_nonneg ‖x‖) sp.lower hd
    τ ≤ c.step → Rates J ι N (cutoff N t d) t (1/T) U S w u h ε c.rates
      (f.spaceConstant e hR he A m) := by
  intro c small
  have tr : TimeRates J N (cutoff N t d) t (1/T) U S w c.rates :=
    r.temporal hd hdT m sp pc (projected_budget ι x) app g sol small
  refine ⟨tr,?_⟩
  intro i hi hi'
  have ht : t i ∈ Ioc 0 T := ⟨r.grading.time_pos hi hi',
    (nodes_mono r.inc hi' le_rfl).trans_eq r.final⟩
  have hs := spatial_rate f e hR he st a sp.toVelocityEstimates g flux he' hh
    stationary approx app ht
  rw [norm_sub_rev]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ι (w (t i))) _).trans
  rw [← map_sub,ι.norm_map,norm_sub_rev (w (t i))]
  exact add_le_add hs (tr.velocity i hi hi')

end CNSAV.Paper
