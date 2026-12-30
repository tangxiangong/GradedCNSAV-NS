import CNSAV.Galerkin
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A finite orthogonal diagonalization of the positive discrete
Stokes operator. This evaluates the quadratic real interpolation
functional, including the constant in its defining integral. -/

namespace CNSAV.Scale
open Set
open scoped RealInnerProductSpace BigOperators

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
    (J : H ≃L[ℝ] V) {s r ℓ p d c : ℝ}

omit [FiniteDimensional ℝ V] in
/-- Symmetry, in the form needed by mathlib's finite spectral theorem. -/
theorem symmetric : (stokesOperator J).toLinearMap.IsSymmetric :=
  stokesOperator_symmetric J

/-- Mass-orthonormal Stokes eigenbasis on the discrete velocity space. -/
noncomputable def modes :=
  (symmetric J).eigenvectorBasis (rfl : Module.finrank ℝ V=Module.finrank ℝ V)

/-- Corresponding stiffness eigenvalues. -/
noncomputable def eig :=
  (symmetric J).eigenvalues (rfl : Module.finrank ℝ V=Module.finrank ℝ V)

/-- A positive eigenvalue on each of the velocity modes. -/
theorem eig_pos (i : Fin (Module.finrank ℝ V)) : 0 < eig J i := by
  have hv : stokesOperator J (modes J i)=eig J i • modes J i :=
    (symmetric J).apply_eigenvectorBasis rfl i
  have hn : modes J i ≠ 0 := (modes J).orthonormal.ne_zero i
  have hj : J.symm (modes J i) ≠ 0 := (map_ne_zero_iff J.symm J.symm.injective).mpr hn
  have h := stokesOperator_energy J (modes J i)
  rw [hv,real_inner_smul_left,real_inner_self_eq_norm_sq,(modes J).orthonormal.1 i,
    one_pow,mul_one] at h
  exact h.symm ▸ sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hj)

/-- Coordinates of a discrete Stokes image. -/
theorem repr_stokes (v : V) (i : Fin (Module.finrank ℝ V)) :
    (modes J).repr (stokesOperator J v) i=eig J i*(modes J).repr v i :=
  (symmetric J).eigenvectorBasis_apply_self_apply rfl v i

/-- A real diagonal multiplier in the discrete eigenbasis. -/
noncomputable def diagonal (a : Fin (Module.finrank ℝ V) → ℝ) : V →ₗ[ℝ] V where
  toFun v := (modes J).repr.symm (WithLp.toLp 2 (fun i => a i*(modes J).repr v i))
  map_add' v w := by
    rw [← map_add]
    congr 1
    ext i
    simp [mul_add]
  map_smul' b v := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    ext i
    simp [mul_left_comm]

/-- Coordinates of the prescribed diagonal multiplier. -/
theorem repr_diagonal (a : Fin (Module.finrank ℝ V) → ℝ) (v : V)
    (i : Fin (Module.finrank ℝ V)) :
    (modes J).repr (diagonal J a v) i=a i*(modes J).repr v i := by
  simp [diagonal]

/-- Multiplier of order s in derivative units, before the common
normalization used for a fractional interpolation norm. -/
noncomputable def power (s : ℝ) : V →ₗ[ℝ] V :=
  diagonal J (fun i => eig J i^(s/2))

/-- Power action on mass coordinates. -/
theorem repr_power (s : ℝ) (v : V) (i : Fin (Module.finrank ℝ V)) :
    (modes J).repr (power J s v) i=eig J i^(s/2)*(modes J).repr v i :=
  repr_diagonal J _ _ _

/-- Order zero is the identity. -/
@[simp] theorem power_zero (v : V) : power J 0 v=v := by
  apply (modes J).repr.injective
  ext i
  simp [repr_power]

/-- Order two is the positive stiffness operator. -/
@[simp] theorem power_two (v : V) : power J 2 v=stokesOperator J v := by
  apply (modes J).repr.injective
  ext i
  rw [repr_power,repr_stokes,div_self (by norm_num : (2:ℝ) ≠ 0),Real.rpow_one]

/-- The product of two multipliers adds their orders. -/
theorem compose (s r : ℝ) (v : V) : power J s (power J r v)=power J (s+r) v := by
  apply (modes J).repr.injective
  ext i
  rw [repr_power,repr_power,repr_power,← mul_assoc,← Real.rpow_add (eig_pos J i),add_div]

/-- Parseval identity in real coordinates. -/
theorem inner_repr (v w : V) :
    ⟪v,w⟫=∑ i, (modes J).repr v i*(modes J).repr w i := by
  rw [← (modes J).sum_inner_mul_inner]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,real_inner_comm v])

/-- Self-adjointness at any real order. -/
theorem transfer (s : ℝ) (v w : V) : ⟪power J s v,w⟫=⟪v,power J s w⟫ := by
  rw [inner_repr J,inner_repr J v]
  exact Finset.sum_congr rfl (fun i _ => by rw [repr_power,repr_power]; ring)

/-- The order-one mass norm is the Dirichlet norm. -/
@[simp] theorem power_one (v : V) : ‖power J 1 v‖=‖J.symm v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← transfer,compose,one_add_one_eq_two,
    power_two,stokesOperator_energy]

/-- Explicit spectral expression for a squared norm of any order. -/
theorem squared (s : ℝ) (v : V) :
    ‖power J s v‖^2=∑ i, eig J i^s*((modes J).repr v i)^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_repr J]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [repr_power,mul_mul_mul_comm,← Real.rpow_add (eig_pos J i),add_halves,sq]

/-- Inserting a stiffness operator raises the order by two. -/
theorem image (s : ℝ) (v : V) : power J s (stokesOperator J v)=power J (s+2) v := by
  rw [← power_two,compose]

end CNSAV.Scale
