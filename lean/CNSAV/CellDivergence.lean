import CNSAV.NormalTrace

/-! Identification of the local classical divergence by distributional testing. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {p : Scalar Ω} {f : Plane → Plane} {φ : Plane → ℝ} {T : Triangle}
    {a : Fin n → Plane} {c : Fin n → ℝ}
    {Y : Fin n → Plane → Plane} {Q : (Fin n → Plane) → (Fin n → ℝ) → Scalar Ω}
variable {O : Set Plane} {g r : Plane → ℝ}

/-- Classical divergence on a physical element. -/
noncomputable def divPoint (f : Plane → Plane) (x : Plane) :=
  fderiv ℝ f x (axis 0) 0+fderiv ℝ f x (axis 1) 1

/-- Interior divergence computed by the two classical derivatives of
a smooth representative. -/
theorem smooth_divergence (hf : ContDiff ℝ ∞ f) : DivIn O f (divPoint f) := by
  rintro φ hφ
  let a (i : Fin 2) (x : Plane) := fderiv ℝ f x (axis i) i
  let b (i : Fin 2) (x : Plane) := fderiv ℝ φ x (axis i)
  have ca (i) : Continuous (a i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))
  have cb (i) : Continuous (b i) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have ia (i) : Integrable (fun x => φ x*a i x) :=
    (hφ.1.continuous.mul (ca i)).integrable_of_hasCompactSupport hφ.2.1.mul_right
  have ib (i) : Integrable (fun x => b i x*f x i) :=
    ((cb i).mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf.continuous))
      |>.integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ _).mul_right
  have he (i) : (∫ x, φ x*a i x)= -(∫ x, b i x*f x i) := by
    have h := classical_partial ((contDiff_piLp _).mp hf i) (axis i) φ hφ
    simp only [component_derivative hf] at h
    exact h
  have hi (x) : ⟪nabla φ x,f x⟫=b 0 x*f x 0+b 1 x*f x 1 := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,b,mul_comm]
  change (∫ x, φ x*(a 0 x+a 1 x))=_
  simp_rw [hi,mul_add]
  rw [integral_add (ia _) (ia _),integral_add (ib _) (ib _),he,he,neg_add]

/-- Uniqueness of an interior divergence against scalar tests,
when one representative is continuous on the whole plane. -/
theorem DivIn.identify (d : DivIn O f g) (b : DivIn O f r) (ho : IsOpen O)
    (hg : Integrable g) (hr : Continuous r) : g =ᵐ[volume.restrict O] r := by
  have hi : LocallyIntegrableOn (fun x => g x-r x) O volume :=
    (hg.locallyIntegrable.sub hr.locallyIntegrable).locallyIntegrableOn O
  have h := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi (by
    intro φ hp hc hs
    have ht : TestOn O φ := ⟨hp,hc,hs⟩
    have h₁ := hg.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hp.continuous hc
    have h₂ : Integrable (fun x => φ x • r x) := hr.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hp.continuous hc
    simp only [smul_eq_mul,mul_sub] at h₁ h₂ ⊢
    rw [integral_sub h₁ h₂,d φ ht,b φ ht,sub_self])
  exact (ae_restrict_iff' ho.measurableSet).mpr (h.mono fun _ hx hu => sub_eq_zero.mp (hx hu))

end CNSAV.Domain
