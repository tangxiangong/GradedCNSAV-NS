import CNSAV.CompactApproximation
import CNSAV.InteriorRegularization
import CNSAV.SolenoidalApprox

/-! The plane operators for the original polygon and the exact dilation laws. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- All plane maps appearing in the solenoidal approximation use
the same fixed balls and the same normalized bump. -/
noncomputable def planeMaps (B : Radii Ω) :
    PlaneMaps (Whole Plane) (Velocity Ω) (MatrixField Ω) where
  first := wholeFirst
  smooth := planeSmooth
  free := planeFree
  supp := carrier
  zero := (spread Ω Plane).toContinuousLinearMap
  cut := localize Ω Plane
  dilate d := scaleAt B.center (1-d)⁻¹ Plane
  moll d := regularize Plane (B.a*d)
  pull := pull B
  tensor := tensorAt B
  radial := radial B

/-- All factors in the dilation interval decrease the mass. -/
theorem inward_mass (B : Radii Ω) (hd : d ∈ Ioo (0:ℝ) (1/2)) (x : Whole Plane) :
    ‖scaleAt B.center (1-d)⁻¹ Plane x‖ ≤ ‖x‖ := by
  have hp : 0 < 1-d := by linarith [hd.2]
  rw [scaleAt_norm _ (inv_pos.mpr hp),inv_inv]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hd.1.le)

/-- Differentiability of smooth expansions, uniform change of variables,
and density in H¹ verify the entire dilation argument. -/
theorem dilations (B : Radii Ω) : Dilations (planeMaps B) B := by
  refine ⟨localize_spread,localize_le Ω,?_,fun _ _ _ => rfl,fun _ h _ hp =>
    pull_derivative B h hp,radial_norm B,fun x _ _ hp hsq => tensorAt_norm B x hp hsq,
    fun _ hd => inward_mass B hd,?_,?_⟩
  · intro z
    change localize Ω Plane (scaleAt B.center 1 Plane z)=_
    rw [scaleAt_one]
    rfl
  · intro d hd x hx
    have hp := inv_pos.mpr (show 0 < 1-d by linarith [hd.2])
    refine ⟨(scaleAt_first B.center hp hx).1,?_⟩
    exact add_le_add (inward_mass B hd x) (scaleAt_energy B.center hp hx).le
  · intro x hx
    obtain ⟨f,hf,he⟩ := first_core _ hx
    obtain ⟨hm,hg⟩ := first_tendsto he
    exact ⟨f,fun n => ⟨hf _,smooth_subset_first (hf n)⟩,hm,hm.norm.add hg.norm⟩

/-- Strictly interior support for sufficiently narrow convolution after
an inward dilation. This is independent of the field's regularity. -/
theorem inward_inside (B : Radii Ω) (hd : d ∈ Ioo (0:ℝ) (1/2))
    (hp : 0 < s) (hs : s ≤ B.a*d) (u : Velocity Ω) :
    carrier (regularize Plane s (scaleAt B.center (1-d)⁻¹ Plane (spread Ω Plane u))) ⊆
      Ω.region := by
  rw [regularize_eq hp]
  intro t ht
  have a := scaled_density hp
  obtain ⟨z,hz,p,he,rfl⟩ := a.support_sum _ hp.le a.radius ht
  obtain ⟨y,hy,rfl⟩ := carrier_shrink B hd _ hz
  exact B.support hd (carrier_spread u hy) (he.trans hs)

/-- Support and distributional divergence rules for this particular
geometry. Only ordinary trace density is used in the last implication. -/
theorem support_rules (B : Radii Ω) (hd : TraceDensity Ω) :
    SupportRules (planeMaps B) B (helm Ω) (core Ω Plane) := by
  have h (d) (hd : d ∈ Ioo (0:ℝ) (1/2)) := mul_pos B.pos hd.1
  have he (d) (hd : d ∈ Ioo (0:ℝ) (1/2)) (x) :
      (planeMaps B).moll d x=(scaled_density (h d hd)).mass x := regularize_eq (h d hd) x
  refine ⟨carrier_spread,fun _ => spread_free,?_,fun _ hs => carrier_shrink B hs,?_,?_,?_,
    fun _ hx hs => localize_free hd hx hs⟩
  · intro d hd x hx
    exact scaleAt_free B.center (inv_pos.mpr (by linarith [hd.2] : 0 < 1-d)) hx
  · intro d hd x hx
    rw [he d hd]
    exact (scaled_density (h _ hd)).free hx
  · intro d hd x t ht
    rw [he d hd] at ht
    have a := scaled_density (h d hd)
    exact a.support_sum x (h d hd).le a.radius ht
  · intro d hd x hs
    rw [he d hd] at hs ⊢
    have a := scaled_density (h d hd)
    exact localize_smooth (a.smoothing x) (a.mass_ae x) hs

end CNSAV.Domain
