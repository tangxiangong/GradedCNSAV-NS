import CNSAV.StationaryKernel

/-! Pressure recovery for arbitrary mass loads on the polygon. The weak Stokes problem is solved before the regularity step. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
variable {p q : Scalar Ω} {G : MatrixField Ω}
namespace Stationary

/-- The momentum residual vanishes on the continuous kernel. The
closed adjoint range of the divergence therefore recovers its unique
normalized L² pressure, even before establishing H¹ regularity. -/
theorem pressure_exists (h : Stokes x u) :
    ∃! p, p ∈ meanZero Ω ∧ ∀ v ∈ dir Ω,
      ⟪grad Ω u,grad Ω v⟫=⟪x,v⟫+⟪p,divergence Ω v⟫ := by
  obtain ⟨J,hj,he⟩ := velocities Ω
  obtain ⟨C,hc,hi⟩ := inf_sup Ω
  let z : tests Ω := ⟨grad Ω u,⟨⟨u,h.boundary⟩,rfl⟩⟩
  let y := z-J.adjoint x
  have eq (w : tests Ω) : ⟪y,w⟫=⟪grad Ω u,grad Ω (J w)⟫-⟪x,J w⟫ := by
    rw [show y=z-J.adjoint x from rfl,inner_sub_left,J.adjoint_inner_left,(hj w).2]
    rfl
  have hy (w : tests Ω) (hw : div Ω w=0) : ⟪y,w⟫=0 := by
    have hd : divergence Ω (J w)=0 := by
      rw [← div_apply w (hj w).2,hw]
      rfl
    rw [eq,h.test _ (hj w).1 (dir_free (trace_density Ω) (hj w).1 hd),sub_self]
  obtain ⟨p,hp,hu⟩ := multiplier hc hi y hy
  have hp' (q : meanZero Ω) (w : tests Ω) :
      ⟪q,div Ω w⟫=⟪(q : Scalar Ω),divergence Ω (J w)⟫ := by
    rw [← div_apply w (hj w).2]
    rfl
  refine ⟨p,⟨p.prop,?_⟩,?_⟩
  · intro v hv
    obtain ⟨w,rfl⟩ := he v hv
    have hw := hp w
    rw [eq,hp'] at hw
    linarith only [hw]
  · rintro q ⟨hq,hq'⟩
    have hh : (⟨q,hq⟩ : meanZero Ω)=p := by
      apply hu
      intro w
      rw [eq,hp',hq' _ (hj w).1,add_sub_cancel_left]
    exact congrArg Subtype.val hh

/-- The weak mixed solution satisfies the correct divergence equation
for a full mass force, with no solenoidality restriction on that force. -/
theorem mixed (Ω : Polygon) :
    ∃ K : Velocity Ω →L[ℝ] Velocity Ω, ∀ x, Stokes x (K x) ∧
      ∃ p ∈ meanZero Ω, divergence Ω (K x)=0 ∧
        ∀ v ∈ dir Ω, ⟪grad Ω (K x),grad Ω v⟫=⟪x,v⟫+⟪p,divergence Ω v⟫ := by
  obtain ⟨K,hk⟩ := velocity Ω
  refine ⟨K,fun x => ?_⟩
  have h := (hk x).1
  obtain ⟨p,⟨hp,he⟩,_⟩ := pressure_exists h
  exact ⟨h,p,hp,free_div h.boundary h.constraint,he⟩

end Stationary

end CNSAV.Domain
