import CNSAV.FixedSpace

/-! Uniform Raviart–Thomas Gagliardo–Nirenberg bounds and the sharp weak convection estimate. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
open Scale LocalLoad
variable {a b t : ℝ}

/-- The energy coordinate has exactly the L² norm of the physical
matrix of first weak derivatives on the polygon. -/
theorem Level.gradient (l : Level Ω A e) (v : l.space.mass) :
    ‖grad Ω (v : Velocity Ω)‖=‖l.space.identify.symm v‖ :=
  l.space.pair.gradient v

/-- Projected velocity constant at q=2/t. At q=2 we use contractivity.
The choice at a finite larger q depends only on the polygon, q and the
fixed analytical coefficient. -/
noncomputable def fluxCost (Ω : Polygon) (A t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ Ioo (0:ℝ) 1 then
    (Literature.gagliardo Ω ht).choose+rtUniform A*A^t else 1

/-- Finite-exponent interpolation for the actual RT projection, including
the mass endpoint. The exponent t need not be the fractional order. -/
theorem Level.Analysis.projected (m : l.Analysis K r) (ht : t ∈ Ioc (0:ℝ) 1)
    (v : l.space.mass) :
    normAt t (l.flux v) ≤ fluxCost Ω A t*‖v‖^t*‖grad Ω (v : Velocity Ω)‖^(1-t) := by
  rcases ht.2.eq_or_lt with h|h
  · subst t
    simp only [fluxCost,Ioo,mem_setOf_eq,lt_self_iff_false,and_false,dif_neg,not_false_eq_true,
      normAt_one,Real.rpow_one,sub_self,Real.rpow_zero,mul_one,one_mul]
    exact (l.scheme.flux.mass v).trans_eq (l.space.mass.subtypeₗᵢ.norm_map v)
  · have hp : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,h⟩
    rw [fluxCost,dif_pos hp,l.gradient]
    exact m.mesh.toRTData.gn hp
      ((Literature.gagliardo Ω hp).choose_spec.velocity l.boundedness) v

set_option maxHeartbeats 1000000 in
/-- The two L⁴ factors give the negative load bound before and after
ordinary no-slip and projected interpolation. -/
theorem Level.Analysis.weak (m : l.Analysis K r) (v w : l.space.mass) :
    negativeNorm l.space.identify (l.convection v w) ≤
      normAt (1/2) (l.flux v)*normAt (1/2) (w : Velocity Ω) ∧
    normAt (1/2) (l.flux v)*normAt (1/2) (w : Velocity Ω) ≤
      rtGN (1/2) A*A*Real.sqrt (‖v‖*‖grad Ω (v : Velocity Ω)‖*
        ‖w‖*‖grad Ω (w : Velocity Ω)‖) := by
  have ht : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have h₀ := l.scheme.negative m.mesh.adv ⟨ht.1.le,ht.2.le⟩ v w
  have h₁ := m.mesh.toRTData.gn ht m.mesh.four v
  have h₂ := m.mesh.four (l.space.mass.subtypeₗᵢ w) (l.scheme.dir w)
  rw [l.space.mass.subtypeₗᵢ.norm_map,l.space.pair.grad] at h₂
  rw [show 1-(1/2:ℝ)=1/2 by norm_num] at h₀ h₁ h₂
  refine ⟨h₀,(mul_le_mul h₁ h₂ (normAt_nonneg _ _) ((normAt_nonneg _ _).trans h₁)).trans_eq ?_⟩
  rw [l.gradient,l.gradient]
  simp only [← Real.sqrt_eq_rpow,Real.sqrt_mul (by positivity : 0 ≤ ‖v‖*‖l.space.identify.symm v‖*‖w‖),
    Real.sqrt_mul (by positivity : 0 ≤ ‖v‖*‖l.space.identify.symm v‖),
    Real.sqrt_mul (norm_nonneg v),rtGN]
  ring

end CNSAV.Domain
