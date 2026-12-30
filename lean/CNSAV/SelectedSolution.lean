import CNSAV.InitialSelection
import CNSAV.SelectedEquation

/-! Continuity at the initial time and the global solution obtained from a fixed mixed refinement. -/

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

/-- Strong continuity at the prescribed datum follows from a single
smallness neighborhood for all spatial levels. -/
theorem continuous_zero (hx : x ∈ free Ω) (w : ∀ n, MixedPath (L n) x) :
    ContinuousWithinAt (selected w 0) (Ici 0) 0 := by
  rw [ContinuousWithinAt,selected_zero p hx w,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [(mass_near_zero a b m hx w (by positivity : 0 < ε/4)).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hs'
  rcases eq_or_lt_of_le (show 0 ≤ s from hs') with rfl|hp
  · rwa [selected_zero p hx w,dist_self]
  have hu := (select_jet a b p m w 0 hp).1
  have hv := (p.mass_limit (solenoidal_density Ω) hx).mono_left along_le
  have hb := le_of_tendsto (hu.sub hv).norm (Eventually.of_forall (hs hp.le))
  rw [dist_eq_norm]
  linarith only [hb,he]

/-- The same limit solves the equation on every finite interval. -/
theorem solution (hx : x ∈ free Ω) (w : ∀ n, MixedPath (L n) x) (T : ℝ) :
    Solution x T (selected w 0) := by
  refine ⟨?_,selected_zero p hx w,fun s hs => (selected_regular a b p m w 0 hs.1).1.1,
    ?_,fun s hs => ⟨_,selected_derivative a b p m w 0 hs.1,
      selected_equation a b p m w hs.1⟩⟩
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl|hp
    · exact (continuous_zero a b p m hx w).mono Icc_subset_Ici_self
    · exact (selected_derivative a b p m w 0 hp).continuousAt.continuousWithinAt
  · intro s hs
    have h := (selected_regular a b p m w 0 hs.1).1
    exact free_div h.1.1 h.2

/-- Identify all the selected derivatives with the ordinary iterated
derivatives of the limit trajectory, locally away from time zero. -/
theorem jets (w : ∀ n, MixedPath (L n) x) (j : ℕ) (ht : 0 < t) :
    iteratedDeriv j (selected w 0) t=selected w j t := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    have he : iteratedDeriv j (selected w 0) =ᶠ[𝓝 t] selected w j := by
      filter_upwards [lt_mem_nhds ht] with s hs using ih hs
    rw [iteratedDeriv_succ,he.deriv_eq,(selected_derivative a b p m w j ht).deriv]

end GalerkinLimit

end CNSAV.Domain
