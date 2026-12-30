import CNSAV.RTTraceSum

/-! The physical Green identity on all smooth scalar tests, with the boundary sum evaluated before closure. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
namespace Raviart
variable {x y z v w : Plane} {f g : Plane → Plane} {T : Triangle}
    {i j : Fin 3} {s t a b c M : ℝ} {φ ψ : Plane → ℝ}
    {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
variable {d e k : Fin n × Fin 3} {V : Fin n → Plane → ℝ}
variable {Y : Fin n → Plane → Plane} {u b : Velocity Ω} {p q : Scalar Ω}

/-- Product rule in the Cartesian trace convention of the divergence. -/
theorem divergence_product (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f) (x : Plane) :
    divPoint (fun y => φ y • f y) x=⟪f x,nabla φ x⟫+⟪divPoint f x,φ x⟫ := by
  rw [divPoint,fderiv_fun_smul (hφ.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  simp [divPoint,PiLp.inner_apply,Fin.sum_univ_two]
  ring

/-- Sum the smooth product formula over all open triangles. The pressure field
here is the scalar divergence and may jump across edges. -/
theorem piecewise_green (mesh : Triangulation Ω n h A) (hs : ∀ i, ContDiff ℝ ∞ (Y i))
    (hu : ∀ i, rep u =ᵐ[volume.restrict (interior (mesh.elem i).cell)] Y i)
    (hq : ∀ i, rep q =ᵐ[volume.restrict (interior (mesh.elem i).cell)] divPoint (Y i))
    (hφ : ContDiff ℝ ∞ φ) (hp : p =ᵐ[area Ω] φ) (hb : b =ᵐ[area Ω] nabla φ) :
    ⟪u,b⟫+⟪q,p⟫=∑ i, ∑ j, edgeFlux (mesh.elem i) (fun x => φ x • Y i x) j := by
  have hi := L2.integrable_inner (𝕜 := ℝ) u b
  have hj := L2.integrable_inner (𝕜 := ℝ) q p
  have hk : IntegrableOn (fun x => ⟪u x,b x⟫+⟪q x,p x⟫) Ω.region := hi.add hj
  rw [L2.inner_def,L2.inner_def,← integral_add hi hj]
  change (∫ x in Ω.region, ⟪u x,b x⟫+⟪q x,p x⟫)=_
  rw [setIntegral_congr_set (open_cells mesh).symm,
    integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet) mesh.disjoint
      (fun i => hk.mono_set (mesh.inside i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smooth_flux _ (hφ.smul (hs i))]
  apply integral_congr_ae
  filter_upwards [((cell_rep mesh u i).symm.trans (hu i)),
    ((cell_rep mesh q i).symm.trans (hq i)),ae_restrict_of_ae_restrict_of_subset
      (mesh.inside i) hp,ae_restrict_of_ae_restrict_of_subset (mesh.inside i) hb]
    with x h₁ h₂ h₃ h₄
  simp only [h₁,h₂,h₃,h₄,divergence_product hφ (hs i)]

/-- Interior and boundary faces cancel against smooth tests with unrestricted
boundary values for the canonical interpolant of a no-slip field. -/
theorem smooth_green (mesh : Triangulation Ω n h A) (hf : Continuous f)
    (hz : ∀ x ∉ Ω.region, f x=0)
    (hu : ∀ i, rep u =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
      interpolant (mesh.elem i) f)
    (hq : ∀ i, rep q =ᵐ[volume.restrict (interior (mesh.elem i).cell)]
      divPoint (interpolant (mesh.elem i) f))
    (hφ : ContDiff ℝ ∞ φ) (hp : p =ᵐ[area Ω] φ) (hb : b =ᵐ[area Ω] nabla φ) :
    ⟪u,b⟫= -⟪q,p⟫ := by
  rw [eq_neg_iff_add_eq_zero,piecewise_green mesh (fun i => polynomial_smooth _ f)
    hu hq hφ hp hb]
  exact cancel_all mesh hf hz hφ.continuous

end Raviart

end CNSAV.Domain
