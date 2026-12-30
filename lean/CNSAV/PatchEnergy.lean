import CNSAV.PairWorkExact

/-! Exact global pressure pairing and mass bound by work for the assembled edge test with arbitrary incident areas. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}
open scoped Classical
variable {D : Set Plane} {I : Set (Fin n)} {i₁ i₂ i₃ : Fin n} {k₁ k₂ k₃ : Fin 3}
variable {G : Fin n → Plane} {p₁ p₂ : Plane} {R P : ℝ}
variable (J : ∀ i, Interface mesh i)

/-- The physical work pairs the actual pressure derivative with the
assembled no-slip velocity. The result is a sum of squares despite
the overlap between selected pairs. -/
theorem patch_energy
    (hg : ∀ i, rep (gradQ Ω q) =ᵐ[volume.restrict (interior (mesh.elem i).cell)] (fun _ => G i))
    (hv : ∀ i, rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] patchTest J G i) :
    ⟪gradQ Ω q,v⟫=∑ i, ‖(J i).reading G‖^2 := by
  have hi : IntegrableOn (fun z => ⟪gradQ Ω q z,v z⟫) Ω.region := L2.integrable_inner (𝕜 := ℝ) _ _
  have he (j : Fin n) :
      (∫ z in interior (mesh.elem j).cell, ⟪gradQ Ω q z,v z⟫)=
        ∑ i, ∫ z in interior (mesh.elem j).cell, ⟪G j,(J i).term G j z⟫ := by
    rw [← patch_work]
    apply integral_congr_ae
    filter_upwards [(cell_rep mesh (gradQ Ω q) j).symm.trans (hg j),
      (cell_rep mesh v j).symm.trans (hv j)] with z hz hw
    rw [hz,hw]
  rw [L2.inner_def]
  change (∫ z in Ω.region, ⟪gradQ Ω q z,v z⟫)=_
  rw [setIntegral_congr_set (open_cells mesh).symm,
    integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet) mesh.disjoint
      (fun i => hi.mono_set (mesh.inside i)),Finset.sum_congr rfl (fun j _ => he j),
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (J i).exact_work G

/-- Each term has two incident cells and overlap at most sixteen.
The mass bound follows on the original mesh with no angle loss. -/
theorem patch_mass
    (hv : ∀ i, rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] patchTest J G i) :
    ‖v‖^2 ≤ 32*AffinePressure.disk*h^2*∑ i, ‖(J i).reading G‖^2 := by
  have he := cell_masses (mesh := mesh) (v := v) (u := patchTest J G)
    (fun i => (hv i).symm)
  rw [← he]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun j _ => patch_integral J G j)).trans
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (J i).pair_mass G)) (by norm_num : 0 ≤ (16:ℝ))).trans_eq
  rw [← Finset.mul_sum]
  ring

end Mixed

end CNSAV.Domain
