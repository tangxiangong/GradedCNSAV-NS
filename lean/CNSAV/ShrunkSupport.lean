import CNSAV.PullLimit

/-! Inward pullbacks of zero extensions recover their entire mass on the polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : ℝ → Whole E} {Y : Whole E}

/-- A field in the mass space whose zero set contains the complement
of the polygon almost everywhere is recovered from its restriction. -/
theorem spread_localize (hz : ∀ᵐ t ∂volume, t ∉ Ω.region → Y t=0) :
    spread Ω E (localize Ω E Y)=Y := by
  apply Lp.ext
  refine (spread_ae _).trans ?_
  filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp (localize_ae Ω Y),hz] with t h h'
  by_cases ht : t ∈ Ω.region
  · exact (indicator_of_mem ht _).trans (h ht)
  · exact (indicator_of_notMem ht _).trans (h' ht).symm

/-- A contraction about the inner ball transports no mass of the
zero extension outside the polygon. The value space can in particular
be the matrix space of weak first derivatives. -/
theorem recover_pull (B : Radii Ω) (hd : d ∈ Ioo (0:ℝ) (1/2)) (v : Mass Ω E) :
    let y := scaleAt B.center (1-d)⁻¹ E (spread Ω E v)
    spread Ω E (localize Ω E y)=y := by
  intro y
  apply spread_localize
  have hp : 0 < 1-d := by linarith [hd.2]
  have hq := inv_pos.mpr hp
  filter_upwards [scaleAt_ae B.center hq (spread Ω E v),
    (zoom_quasi B.center hq).ae_eq (spread_ae v)] with t ht hv h
  apply ht.trans
  apply hv.trans
  apply indicator_of_notMem
  intro hz
  have hi := B.support hd (subset_closure hz) (y := (0:Plane))
    (by simpa using (mul_pos B.pos hd.1).le)
  have he (w) : B.shrink d w=zoom B.center (1-d) w := by unfold Radii.shrink zoom; module
  rw [add_zero,he,inverse_zoom B.center hp] at hi
  exact h hi

/-- When the inputs are supported by the polygon, strong convergence
after localization implies convergence in the whole-plane mass space. -/
theorem pull_spread_limit {v : Mass Ω E} (B : Radii Ω)
    (h : Tendsto (fun d => localize Ω E (scaleAt B.center (1-d)⁻¹ E (spread Ω E v)))
      (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun d => scaleAt B.center (1-d)⁻¹ E (spread Ω E v))
      (𝓝[>] 0) (𝓝 (spread Ω E v)) := by
  apply (((spread Ω E).continuous.tendsto v).comp h).congr'
  filter_upwards [inward_eventually] with d hd
  exact recover_pull B hd v

end CNSAV.Domain
