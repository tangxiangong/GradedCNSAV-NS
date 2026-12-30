import CNSAV.ClassicalTest

/-! Integral formulas in mass coordinates and scalar integration by
parts with smooth compact test functions. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}

/-- The L² inner product is the integral on the plane of the
pointwise inner product of the two zero extensions. -/
theorem rep_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : Mass Ω E) : ⟪x,y⟫=∫ z, ⟪rep x z,rep y z⟫ := by
  rw [L2.inner_def]
  change (∫ z in Ω.region, ⟪x z,y z⟫)=_
  rw [← integral_indicator Ω.isOpen.measurableSet]
  refine integral_congr_ae (Eventually.of_forall (fun z => ?_))
  by_cases hz : z ∈ Ω.region <;> simp [rep,hz]

/-- Scalar special case in multiplication notation. -/
theorem scalar_pair (p q : Scalar Ω) : ⟪p,q⟫=∫ z, rep p z*rep q z := by
  rw [rep_pair]
  simp [mul_comm]

/-- Split a mass inner product into the sum of the ordinary
inner products of the components. -/
theorem component_pair {ι : Type*} [Fintype ι] (x y : Mass Ω (EuclideanSpace ℝ ι)) :
    ⟪x,y⟫=∑ j, ⟪coord Ω j x,coord Ω j y⟫ := by
  simp only [L2.inner_def]
  rw [← integral_finset_sum _ (fun i _ => L2.integrable_inner (𝕜 := ℝ) _ _)]
  refine integral_congr_ae ?_
  have hc (v : Mass Ω (EuclideanSpace ℝ ι)) : ∀ᵐ z ∂area Ω, ∀ i, coord Ω i v z=v z i :=
    ae_all_iff.mpr (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp v)
  filter_upwards [hc x,hc y] with z hx hy
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl (fun j _ => by rw [hx,hy])

/-- The L² pairing with a scalar test uses its smooth representative. -/
theorem Test.pair (hφ : Test Ω φ) (q : Scalar Ω) : ⟪hφ.mass,q⟫=∫ z, φ z*rep q z := by
  rw [scalar_pair]
  exact integral_congr_ae (hφ.representative.mono
    (fun z hz => congrArg (· * rep q z) hz))

/-- Integration by parts for a weak derivative against a compact test. -/
theorem Diff.parts {p : Scalar Ω} (h : Diff false j p q) (hφ : Test Ω φ) :
    ⟪hφ.mass,q⟫= -⟪(hφ.along (axis j)).mass,p⟫ := by
  rw [hφ.pair,(hφ.along _).pair]
  exact h _ hφ.scalar

/-- A scalar L² field vanishing against all compactly supported
smooth tests is the zero class. -/
theorem scalar_separate (h : ∀ φ, ∀ hφ : Test Ω φ, ⟪hφ.mass,q⟫=0) : q=0 := by
  have he := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((rep_integrable q).locallyIntegrable.locallyIntegrableOn Ω.region) (by
      intro φ hφ hc ht
      have hf : Test Ω φ := ⟨hφ,ht⟩
      exact (hf.pair q).symm.trans (h _ hf))
  apply rep_ext
  have hz : rep q =ᵐ[area Ω] 0 := (ae_restrict_iff' Ω.isOpen.measurableSet).mpr he
  exact hz.trans (ae_restrict_of_ae rep_zero.symm)

/-- A Cartesian component of a scalar gradient is the classical
directional derivative for each compact test. -/
theorem Test.direction (hφ : Test Ω φ) (j : Fin 2) :
    Domain.coord Ω j (Domain.gradQ Ω hφ.mass)=(hφ.along (axis j)).mass := by
  rw [hφ.gradQ]
  exact rep_ext (ae_restrict_of_ae ((hφ.nabla.coord j).trans
    (hφ.along (axis j)).representative.symm))

/-- Compute the divergence pairing from its two coordinate derivatives. -/
theorem divergence_test (hφ : Test Ω φ) (hu : u ∈ dir Ω) :
    ⟪hφ.mass,divergence Ω u⟫= -⟪gradQ Ω hφ.mass,u⟫ := by
  have h := grad_spec (dir_first _ hu)
  rw [divergence,LinearMap.comp_apply,trace,LinearMap.add_apply,inner_add_right,
    (h 0 0).parts hφ,(h 1 1).parts hφ,component_pair,Fin.sum_univ_two,hφ.direction,hφ.direction]
  ring

end CNSAV.Domain
