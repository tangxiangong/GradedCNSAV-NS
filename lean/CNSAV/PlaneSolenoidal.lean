import CNSAV.EssentialSupport
import CNSAV.CellDivergence
import CNSAV.ZoomTest

/-! Whole-plane solenoidality, weak zero normal trace and scaling. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {c t : Plane} {s d : ℝ} {B : Radii Ω}

/-- The gradient of a smooth compactly supported scalar is a mass test. -/
theorem nabla_mem (hφ : TestOn univ φ) : MemLp (nabla φ) 2 volume := by
  have hs : ContDiff ℝ ∞ (nabla φ) := (contDiff_piLp _).mpr fun _ =>
    (hφ.1.fderiv_right (by simp)).clm_apply contDiff_const
  apply hs.continuous.memLp_of_hasCompactSupport
  refine IsCompact.of_isClosed_subset hφ.2.1 (isClosed_tsupport _) ?_
  refine (support_under (f := fderiv ℝ φ) ?_).trans (tsupport_fderiv_subset ℝ)
  intro t ht
  ext j
  simp [ht]

/-- Mass version of a scalar test gradient. -/
noncomputable def planeTest {φ : Plane → ℝ} (hφ : TestOn univ φ) :=
  (nabla_mem hφ).toLp (nabla φ)

/-- Mass fields orthogonal to all gradients of compactly supported
scalar tests on the plane. -/
noncomputable def planeFree : Submodule ℝ (Whole Plane) :=
  linearClass (fun x => ∀ φ, ∀ hφ : TestOn univ φ, ⟪planeTest hφ,x⟫=0)
    (fun _ _ => inner_zero_right _) (by
      intro x y hx hy c φ hφ
      rw [inner_add_right,inner_smul_right,hx _ hφ,hy _ hφ,mul_zero,add_zero])

/-- Distributional characterization of the plane subspace. -/
theorem plane_free_iff : x ∈ planeFree ↔ ∀ φ, TestOn univ φ → (∫ t, ⟪nabla φ t,x t⟫)=0 := by
  have h (φ) (hφ : TestOn univ φ) : ⟪planeTest hφ,x⟫=∫ t, ⟪nabla φ t,x t⟫ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((nabla_mem hφ).coeFn_toLp.mono (fun t ht =>
      congrArg (fun z => ⟪z,x t⟫) ht))
  exact ⟨fun hx φ hφ => (h φ hφ).symm.trans (hx φ hφ),
    fun hx φ hφ => (h φ hφ).trans (hx φ hφ)⟩

/-- Restrict a full-plane test to H¹ on the polygon, without
imposing a boundary condition on its trace. -/
theorem localize_test (Ω : Polygon) (hφ : TestOn univ φ) :
    ∃ q ∈ scalarFirst Ω false, gradQ Ω q=localize Ω Plane (planeTest hφ) := by
  have hm : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  let q := localize Ω ℝ (hm.toLp φ)
  have he : rep q =ᵐ[area Ω] φ := (rep_ae q).trans ((localize_ae Ω _).trans
    (ae_restrict_of_ae hm.coeFn_toLp))
  have hg : ScalarGrad false q (localize Ω Plane (planeTest hφ)) := by
    intro i
    apply (classical_partial (O := univ) hφ.1 (axis i)).localize Ω.isOpen (subset_univ _) he.symm
    have h : (planeTest hφ) =ᵐ[volume] nabla φ := (nabla_mem hφ).coeFn_toLp
    have h₁ := restrict_component Ω (planeTest hφ) i
    exact EventuallyEq.trans (ae_restrict_of_ae (h.symm.mono
      (fun _ ht => congrArg (fun z : Plane => z i) ht))) h₁
  exact ⟨q,⟨_,hg⟩,(scalarGradient Ω false).eval hg⟩

/-- The zero extension of a solenoidal normal-zero velocity is
divergence-free against all plane tests, even across the boundary. -/
theorem spread_free (hu : helm Ω u=u) : spread Ω Plane u ∈ planeFree := by
  intro φ hφ
  obtain ⟨q,hq,he⟩ := localize_test Ω hφ
  have hz := (free_iff.mp (helm_fixed.mp hu)) q hq
  rw [he,real_inner_comm,L2.inner_def] at hz
  rw [L2.inner_def,← hz]
  have h : (fun t => ⟪planeTest hφ t,spread Ω Plane u t⟫) =ᵐ[volume]
      Ω.region.indicator (fun t => ⟪planeTest hφ t,u t⟫) := by
    filter_upwards [spread_ae u] with t ht
    by_cases h : t ∈ Ω.region <;> simp only [ht,rep,indicator_of_mem,indicator_of_notMem,
      h,inner_zero_right,not_false_eq_true]
  rw [integral_congr_ae h,integral_indicator Ω.isOpen.measurableSet]
  exact integral_congr_ae ((localize_ae Ω (planeTest hφ)).symm.mono
    fun t ht => congrArg (fun z => ⟪z,u t⟫) ht)

end CNSAV.Domain
