import CNSAV.Dilation

/-! Bessel potential norms on the plane, and applicability of the
inhomogeneous Kato–Ponce inequality with L² output. -/

namespace CNSAV.FEM
open Set Filter Scale Spatial
open scoped Topology

variable {R W M : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Ω : Polygon} {B : Radii Ω} {d A r : ℝ} {X : Fields W} {P : W →L[ℝ] W}
variable {D : PlaneMaps R W M} {Z : Submodule ℝ W}
variable {T U : ClassNorm R} {S : Sobolev W}

/-- Whole-plane norm measurements. The index t stands for 2/q
in Lq. Each component multiplication is used on H^(1+r) × H^r. -/
structure Bessel (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R] where
  /-- Ordinary Lebesgue norm of a vector field. -/
  lp : ℝ → R → ℝ
  /-- Lebesgue norm of the componentwise Bessel multiplier with
  symbol (1+|ξ|²)^(r/2) on compact smooth inputs. -/
  potential : ℝ → R → ℝ
  /-- Product of component j of the first field and the second field. -/
  mul : Fin 2 → R →ₗ[ℝ] R →ₗ[ℝ] R
  /-- Partial derivatives with their action on the Sobolev domain. -/
  partialMap : Fin 2 → R →ₗ[ℝ] R
  /-- Homogeneous derivative norm at order 1+r. -/
  homogeneous : R → ℝ
  /-- Pullback by x ↦ ℓx. -/
  rescale : ℝ → R → R
  /-- Nonnegativity of each Lebesgue norm. -/
  nonneg : ∀ t v, 0 ≤ lp t v
  /-- Nonnegativity of the potential norms. -/
  pos : ∀ t v, 0 ≤ potential t v

/-- The restrictions in Grafakos–Oh (2014), Theorem 1, in dimension
two with target 2. The indices are doubled reciprocal exponents,
so index 0 means infinity and index 2 is excluded. -/
structure GOIndices (r a b c d : ℝ) : Prop where
  /-- Strict differential order threshold n/2−n or 0. -/
  order : max 0 (2/2-2) < r
  /-- First pair of Lebesgue exponents. -/
  first : a ∈ Ico (0:ℝ) 2 ∧ b ∈ Ico (0:ℝ) 2 ∧ a+b=1
  /-- Second pair of Lebesgue exponents. -/
  second : c ∈ Ico (0:ℝ) 2 ∧ d ∈ Ico (0:ℝ) 2 ∧ c+d=1

/-- The endpoint (∞,2) and the finite pair (2/r,2/(1-r))
are simultaneously allowed for the inhomogeneous rule. -/
theorem go_indices (hr : r ∈ Ioo (0:ℝ) (1/2)) : GOIndices r 0 1 r (1-r) := by
  obtain ⟨hl,hu⟩ := hr
  constructor
  · exact max_lt hl (by linarith)
  · norm_num
  · exact ⟨⟨hl.le,by linarith⟩,⟨by linarith,by linarith⟩,by ring⟩

variable {N : Bessel R} {x y v : R}

/-- Grafakos–Oh (2014), Theorem 1, inhomogeneous estimate
(arXiv:1303.5144v1 (2), author manuscript (3)), specialized
to L² output and compactly supported smooth arguments. Its
componentwise version follows by the finite triangle inequality. -/
def SmoothLeibniz (N : Bessel R) (smooth : Submodule ℝ R) (r A : ℝ) :=
  GOIndices r 0 1 r (1-r) → ∀ x ∈ smooth, ∀ y ∈ smooth, ∀ j,
    N.potential 1 (N.mul j x y) ≤
      A*(N.lp 0 x*N.potential 1 y+N.potential r x*N.lp (1-r) y)

/-- Continuity of the two finite-exponent factors, stated separately
from the product rule. The potential of a rough field is measured by
the unique limit of the Fourier norms on the smooth core. -/
structure FiniteFactors (D : PlaneMaps R W M) (N : Bessel R) (T : ClassNorm R)
    (r A : ℝ) : Prop where
  /-- The lower-order field converges at the critical Lebesgue exponent. -/
  low : ∀ y ∈ T.space, ∀ z ∈ T.space,
    N.lp (1-r) z ≤ N.lp (1-r) y+A*T.size (z-y)
  /-- The critical Lebesgue norm of the positive-order potential is
  the limit of the explicit smooth norms, with a quantitative error. -/
  middle : ∀ x ∈ D.first.space, ∃ w, N.lp r w ≤ A*D.first.size x ∧
    ∀ z ∈ D.smooth, |N.potential r z-N.lp r w| ≤ A*D.first.size (z-x)

/-- Ordinary whole-plane Sobolev and Bessel potential identities.
T and U carry the H^r and H^(1+r) norms. -/
structure PlaneNorms (D : PlaneMaps R W M) (N : Bessel R) (T U : ClassNorm R)
    (r A : ℝ) : Prop where
  /-- Positive common constant including the fixed Sobolev constants. -/
  one : 1 ≤ A
  /-- Equivalence of the intrinsic H^r norm and the Bessel potential norm. -/
  equivalence : ∀ z ∈ D.smooth,
    T.size z ≤ A*N.potential 1 z ∧ N.potential 1 z ≤ A*T.size z
  /-- Compactly supported smooth products. -/
  product : ∀ x ∈ D.smooth, ∀ y ∈ D.smooth, ∀ j, N.mul j x y ∈ D.smooth
  /-- Embedding H^r ⊂ L^(2/(1-r)). -/
  low : ∀ z ∈ T.space, N.lp (1-r) z ≤ A*T.size z
  /-- Both finite factors are continuous on their natural domains. -/
  factors : FiniteFactors D N T r A
  /-- Upper embedding with inhomogeneous and homogeneous terms separated. -/
  high : ∀ z ∈ U.space, N.lp 0 z ≤ A*(‖z‖+N.homogeneous z)
  /-- Bound for the homogeneous term. -/
  highest : ∀ z ∈ U.space, N.homogeneous z ≤ U.size z
  /-- Mass controlled by the H^r norm. -/
  mass : ∀ z ∈ T.space, ‖z‖ ≤ T.size z
  /-- Continuous inclusions between the three orders. -/
  chain : ∀ z ∈ U.space, z ∈ D.first.space ∧
    ‖z‖ ≤ D.first.size z ∧ D.first.size z ≤ U.size z
  /-- Two-dimensional scaling of mass, supremum and homogeneous norm. -/
  scaling : ∀ z ∈ U.space, ∀ ℓ : ℝ, 0 < ℓ → N.rescale ℓ z ∈ U.space ∧
    N.lp 0 (N.rescale ℓ z)=N.lp 0 z ∧ ‖N.rescale ℓ z‖=ℓ⁻¹*‖z‖ ∧
    N.homogeneous (N.rescale ℓ z)=ℓ^r*N.homogeneous z
  /-- Triangle inequality for the essential supremum. -/
  triangle : ∀ x ∈ U.space, ∀ y ∈ U.space, N.lp 0 (x+y) ≤ N.lp 0 x+N.lp 0 y
  /-- Elementary L∞ × L² multiplication. -/
  holder : ∀ x ∈ U.space, ∀ y ∈ T.space, ∀ j,
    ‖N.mul j x y‖ ≤ N.lp 0 x*‖y‖
  /-- Inclusion of the smooth functions at the lower order. -/
  smoothLow : D.smooth ≤ T.space
  /-- Inclusion at the upper order. -/
  smoothHigh : D.smooth ≤ U.space

/-- Whole-plane density in a normed function class, with the
approximants in the smooth core. -/
def Core (T : ClassNorm R) (smooth : Submodule ℝ R) :=
  ∀ x ∈ T.space, ∃ f : ℕ → R, (∀ n, f n ∈ smooth) ∧
    Tendsto (fun n => T.size (f n-x)) atTop (𝓝 0)

/-- Closedness of a Sobolev ball in the mass topology. -/
def ClosedBalls (T : ClassNorm R) :=
  ∀ b, IsClosed {x | x ∈ T.space ∧ T.size x ≤ b}

variable (p : PlaneNorms D N T U r A) (hr : r ∈ Ioo (0:ℝ) (1/2))

include p

/-- The supremum bound before balancing the scale. -/
theorem PlaneNorms.scaled (hv : v ∈ U.space) (hℓ : 0 < d) :
    N.lp 0 v ≤ A*(d⁻¹*‖v‖+d^r*U.size v) := by
  obtain ⟨hm,hl,hq,hs⟩ := p.scaling _ hv d hℓ
  have h := p.high _ hm
  rw [hl,hq,hs] at h
  have ha := p.one
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (p.highest _ hv) (by positivity)))
    (zero_le_one.trans ha))

/-- Simple continuous embedding for convergence of approximants. -/
theorem PlaneNorms.sup (hv : v ∈ U.space) :
    N.lp 0 v ≤ 2*A*U.size v := by
  obtain ⟨_,hm,hh⟩ := p.chain _ hv
  have ht := p.scaled hv zero_lt_one
  rw [inv_one,one_mul,Real.one_rpow,one_mul] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left (hm.trans hh) (zero_le_one.trans p.one)]

include hr

/-- Keep both finite-exponent factors explicit in the smooth
product estimate. This estimate precedes both Sobolev embeddings. -/
theorem PlaneNorms.smooth_estimate (go : SmoothLeibniz N D.smooth r A)
    (hx : x ∈ D.smooth) (hy : y ∈ D.smooth) (j : Fin 2) :
    T.size (N.mul j x y) ≤ A^3*(N.lp 0 x*T.size y+N.potential r x*N.lp (1-r) y) := by
  have ha := zero_le_one.trans p.one
  have h := go (go_indices hr) _ hx _ hy j
  have he := (p.equivalence _ hy).2
  have hz := (p.equivalence _ (p.product _ hx _ hy j)).1
  have hm := h.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left he (N.nonneg _ _)) le_rfl) ha)
  apply (hz.trans (mul_le_mul_of_nonneg_left hm ha)).trans
  have h₁ := N.pos r x
  have h₂ := N.nonneg (1-r) y
  linarith only [mul_le_mul_of_nonneg_right p.one
    (show 0 ≤ A^2*N.potential r x*N.lp (1-r) y by positivity)]

end CNSAV.FEM
