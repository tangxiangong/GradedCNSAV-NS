import CNSAV.FourierPotential
import CNSAV.Directional

/-! Comparing scalar and two-component Fourier and Lebesgue norms without changing exponents. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r A C : ℝ} {hs : strong Ω ≤ bounded Ω}
variable {x y z : Whole Plane} {G H : Whole Tensor} {φ : Plane → ℝ} {f : Plane → Plane}
variable {t : ℝ}

/-- A scalar coordinate of a field cannot have larger Lp norm.
The finiteness hypothesis prevents conversion of infinity to zero. -/
theorem scalarLp_le (h : MemLp f (index t) volume) (j : Fin 2) :
    scalarLp t (fun z => f z j) ≤ (eLpNorm f (index t) volume).toReal :=
  ENNReal.toReal_mono h.2.ne (eLpNorm_mono (fun z => PiLp.norm_apply_le (f z) j))

/-- Minkowski's inequality bounds the vector L² norm by the sum
of the two scalar norms. -/
theorem vector_mass_le (h : MemLp f 2 volume) :
    (eLpNorm f 2 volume).toReal ≤ scalarLp 1 (fun z => f z 0)+scalarLp 1 (fun z => f z 1) := by
  let a (j : Fin 2) (z : Plane) := f z j
  let b j := fun z => ‖a j z‖
  have hm (j : Fin 2) : MemLp (a j) 2 volume := h.of_le
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_aestronglyMeasurable h.1)
    (Eventually.of_forall (fun z => PiLp.norm_apply_le (f z) j))
  have he : eLpNorm f 2 volume ≤ eLpNorm (a 0) 2 volume+eLpNorm (a 1) 2 volume := by
    have h₁ : eLpNorm f 2 volume ≤ eLpNorm (b 0+b 1) 2 volume := by
      apply eLpNorm_mono
      intro z
      have ht := norm_add_le (f z 0 • axis 0) (f z 1 • axis 1)
      rw [axis_expansion,norm_smul,norm_smul,axis,axis,EuclideanSpace.norm_single,
        EuclideanSpace.norm_single,norm_one,mul_one,mul_one] at ht
      rw [Pi.add_apply,Real.norm_of_nonneg (by unfold b; positivity)]
      exact ht
    have h₂ := eLpNorm_add_le (p := 2) (hm 0).norm.1 (hm 1).norm.1 (by norm_num)
    rw [eLpNorm_norm,eLpNorm_norm] at h₂
    exact h₁.trans h₂
  simp only [scalarLp,index_one]
  rw [← ENNReal.toReal_add (hm 0).2.ne (hm 1).2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hm 0).2.ne,(hm 1).2.ne⟩) he

/-- Bound a Schwartz factor by the Lebesgue norm of its representative. -/
theorem testCoordinate_le (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (he : x =ᵐ[volume] f) (t : ℝ) (j : Fin 2) :
    scalarLp t (testCoordinate hf hc j) ≤ planeLp t x := by
  rw [planeLp,eLpNorm_congr_ae he]
  exact scalarLp_le (hf.continuous.memLp_of_hasCompactSupport hc) j

/-- The scalar Bessel potential on one coordinate is bounded by
the corresponding vector potential. -/
theorem scalarLift_le (he : x =ᵐ[volume] f) (h : MemLp (vectorLift r x) (index t) volume)
    (j : Fin 2) :
    scalarLp t (scalarLift r (fun z => f z j)) ≤ (potentials r).potential t x := by
  rw [← lift_component r he]
  exact scalarLp_le h j

end CNSAV.Domain
