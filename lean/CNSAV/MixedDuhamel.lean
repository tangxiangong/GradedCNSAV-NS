import CNSAV.DuhamelForce
import CNSAV.LevelSemigroup
import CNSAV.MixedPath

/-! The two nonlinear Bochner integrals on a physical mesh, using the projected exponential of its stiffness operator. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {a : Heat K (helm Ω)} {t s : ℝ} {f : ℝ → Velocity Ω} {w : MixedPath l x}
    {hs : strong Ω ≤ bounded Ω}

/-- The actual RT-advected forcing before testing in the mixed
velocity kernel. -/
noncomputable def MixedPath.load (w : MixedPath l x) (s : ℝ) :=
  advect Ω (l.flux (w.velocity s)) (w.velocity s)

/-- Restricting the bilinear map to a fixed mesh makes the
unprojected load continuous. No uniform inverse bound is used. -/
theorem MixedPath.load_continuous (w : MixedPath l x) : Continuous w.load := by
  let g := LinearMap.mk₂ ℝ (fun y z : l.space.mass => advect Ω (l.flux y) z)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  let G : l.space.mass →L[ℝ] l.space.mass →L[ℝ] Velocity Ω :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp g)
  exact (G.continuous.comp w.flow.cont).clm_apply w.flow.cont

/-- The difference of the two unprojected advective forces. -/
noncomputable def MixedPath.loadError (w : MixedPath l x) (f : ℝ → Velocity Ω) (s : ℝ) :=
  advect Ω (f s) (f s)-w.load s

/-- The integrand with the difference of projected Stokes operators. -/
noncomputable def MixedPath.transport (w : MixedPath l x) (a : Heat K (helm Ω)) (t s : ℝ) :=
  (a.E (t-s)-l.heat (t-s)) (w.load s)

/-- The integrand of the nonlinear difference. In weak form this is
the action on the row divergence of the stress difference. -/
noncomputable def MixedPath.nonlinear (w : MixedPath l x) (a : Heat K (helm Ω))
    (f : ℝ → Velocity Ω) (t s : ℝ) := a.E (t-s) (w.loadError f s)

/-- The strong comparison formula, including both endpoint
integrability statements for each positive observation time. -/
structure MixedPath.Duhamel (w : MixedPath l x) (a : Heat K (helm Ω))
    (f : ℝ → Velocity Ω) (t : ℝ) : Prop where
  /-- First Bochner integrability. -/
  transport : IntegrableOn (w.transport a t) (Ioo 0 t)
  /-- Second Bochner integrability. -/
  nonlinear : IntegrableOn (w.nonlinear a f t) (Ioo 0 t)
  /-- The initial contribution uses the difference on the very same datum. -/
  identity : f t-w.velocity t=(a.E t-l.heat t) x-
    (∫ s in Ioo 0 t, w.transport a t s)-∫ s in Ioo 0 t, w.nonlinear a f t s

/-- Both variation-of-constants formulas from the physical equations
on the same polygon. Strong continuity at zero and the force estimate
are enough to pass from the interior to the full observation interval. -/
theorem MixedPath.duhamel (w : MixedPath l x) (a : Heat K (helm Ω))
    (ex : Exact (fields hs) K (helm Ω) x T R f)
    (p : ContinuousStokes (fields hs) K (helm Ω) C)
    (e : FieldEstimates (fields hs) (helm Ω) ε C)
    (he : ε ∈ Ioo (0:ℝ) (1/2)) (ht : t ∈ Ioc 0 T) : w.Duhamel a f t := by
  have n := motion_of_flow (G := w.load) w.flow (fun _ => l.scheme.load _ _) T
  have q := discrete_inverse l.space.identify l.space.mass.subtypeₗᵢ
  obtain ⟨b⟩ := q.heat_exists
  have hi := ex.integrable p e he.1 (by linarith [he.2]) a ht
  obtain ⟨h₁,h₂,h⟩ := difference_duhamel ex.motion n p.inverse q a b ht hi
    w.load_continuous.continuousOn
  let H := fun s => (a.E (t-s)-b.E (t-s)) (w.load s)
  have hH : H =ᵐ[volume.restrict (Ioo 0 t)] w.transport a t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [MixedPath.transport,Level.heat,← b.matrix (sub_nonneg.mpr hs.2.le)]
  rw [b.matrix ht.1.le,integral_congr_ae hH] at h
  exact ⟨h₁.congr hH,h₂,h⟩

end CNSAV.Domain
