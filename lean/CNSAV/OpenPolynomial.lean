import CNSAV.PolynomialFields

/-! Pointwise local degree certificates for evaluating quadrature rules inside open cells. -/

namespace CNSAV.FEM
open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology
variable {i j m n : ℕ} {x y a b : ℝ} {φ ψ : Plane → ℝ} {T : Triangle}
variable {k : ℕ} {f g : Plane → Plane}

/-- Local degree with equality at every interior point, including
each quadrature node. -/
def OpenPoly (T : Triangle) (k : ℕ) (φ : Plane → ℝ) :=
  ∃ p, Polynomial k p ∧ EqOn φ p (interior T.cell)

/-- A specified vector representative on an open cell. -/
def OpenVector (T : Triangle) (k : ℕ) (f : Plane → Plane) :=
  ∀ j, OpenPoly T k (fun x => f x j)

/-- A global polynomial provides its own local representative. -/
theorem Polynomial.openPoly (hp : Polynomial k φ) (T : Triangle) : OpenPoly T k φ :=
  ⟨_,hp,fun _ _ => rfl⟩

/-- The a.e. formulation follows for element integration. -/
theorem OpenPoly.localPoly (hp : OpenPoly T k φ) : LocalPoly T k φ := by
  obtain ⟨p,hp,he⟩ := hp
  exact ⟨_,hp,(ae_restrict_mem isOpen_interior.measurableSet).mono (fun _ hx => he hx)⟩

/-- Increase a local degree bound. -/
theorem OpenPoly.mono (hp : OpenPoly T k φ) (h : k ≤ n) : OpenPoly T n φ := by
  obtain ⟨p,hp,he⟩ := hp
  exact ⟨p,hp.mono h,he⟩

/-- Local degree of a weighted pointwise function. -/
theorem OpenPoly.scale (hp : OpenPoly T k φ) (a : ℝ) :
    OpenPoly T k (fun x => a*φ x) := by
  obtain ⟨p,hp,he⟩ := hp
  exact ⟨_,hp.scale a,fun _ hx => congrArg (a * ·) (he hx)⟩

/-- Local degree of an addition. -/
theorem OpenPoly.add (hp : OpenPoly T k φ) (hq : OpenPoly T k ψ) :
    OpenPoly T k (fun x => φ x+ψ x) := by
  obtain ⟨p,hp,he⟩ := hp
  obtain ⟨q,hq,hf⟩ := hq
  exact ⟨_,hp.add hq,fun _ hx => congrArg₂ (· + ·) (he hx) (hf hx)⟩

/-- Total degrees add in a pointwise product. -/
theorem OpenPoly.mul (hp : OpenPoly T k φ) (hq : OpenPoly T n ψ) :
    OpenPoly T (k+n) (fun x => φ x*ψ x) := by
  obtain ⟨p,hp,he⟩ := hp
  obtain ⟨q,hq,hf⟩ := hq
  exact ⟨_,hp.mul hq,fun _ hx => congrArg₂ (· * ·) (he hx) (hf hx)⟩

/-- Integrands of plane mass matrices and vector loads. -/
theorem OpenVector.inner (hp : OpenVector T k f) (hq : OpenVector T n g) :
    OpenPoly T (k+n) (fun x => ⟪f x,g x⟫) := by
  have h := ((hp 0).mul (hq 0)).add ((hp 1).mul (hq 1))
  simpa [PiLp.inner_apply,Fin.sum_univ_two,mul_comm] using h

/-- Integrand of the squared mass of a local vector. -/
theorem OpenVector.square (hp : OpenVector T k f) :
    OpenPoly T (k+k) (fun x => ‖f x‖^2) := by
  simpa only [real_inner_self_eq_norm_sq] using hp.inner hp

end CNSAV.FEM
