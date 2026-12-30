import CNSAV.BrokenTransfer
import CNSAV.ElementProducts

/-! Piecewise polynomial inverse inequalities and their use on the
Stokes lift error. The piecewise second derivative is estimated by
subtracting a conforming affine interpolant. -/

namespace CNSAV.FEM
open Spatial
open scoped RealInnerProductSpace

variable {W M Q H V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Fields W} {K P : W →L[ℝ] W} {J : H ≃L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
    {C A h : ℝ}
open Set MeasureTheory Filter
variable {Ω : Polygon} {n k : ℕ} {mesh : Triangulation Ω n h A}
    {F : Forms X P M Q} {E : Pair F J ι} {Y : Pressures Q} {D : W →L[ℝ] W}
variable {e : Element} {L : Coordinates W Q} {u v w : W}
variable {S : Sobolev W} {r : ℝ} {B : W → ℝ}

/-- Identification of a polygonal Sobolev space by ordinary whole-plane
differences. The first criterion is for the field and the second for
its gradient. -/
structure DifferenceSpaces (X : Fields W) (L : Coordinates W Q)
    (S : Sobolev W) (r A : ℝ) : Prop where
  /-- Sobolev characterization at order r. -/
  field : Criterion ⊤ Norm.norm L.value S.low r A
  /-- Gradient characterization at order 1+r. -/
  gradient : Criterion X.dir X.grad L.gradient S.high r A
  /-- Reference extension estimate for vector values. -/
  vector : ReferenceExtension Plane r A
  /-- Reference extension estimate for tensor values. -/
  tensor : ReferenceExtension Tensor r A

/-- Elementwise derivative norms and elementary affine approximation.
B measures the mass of the elementwise second derivatives. -/
structure BrokenFields (mesh : Triangulation Ω n h A) (E : Pair F J ι)
    (L : Coordinates W Q) (B : W → ℝ) : Prop where
  /-- Harmless diameter bound by an enlarged domain constant. -/
  diameter : h ≤ A
  /-- Cell representatives for a fixed-degree polynomial. The last
  inequality is the ordinary first-derivative inverse estimate on one cell. -/
  polynomial : ∀ v, PiecePoly mesh 6 (L.value v) →
    ∃ b : Pieces mesh Plane, assemble b.value =ᵐ[volume] L.value v ∧ b.mass ≤ ‖v‖^2 ∧
      ∀ i, h^2*massSq (b.gradient i) ≤ A^2*massSq (b.value i)
  /-- The gradient of a piecewise H² field in reference coordinates. -/
  pieces : ∀ z ∈ X.reg, ∀ v ∈ E.vel, ∃ b : Pieces mesh Tensor,
    assemble b.value =ᵐ[volume] L.gradient (z-v) ∧ b.mass ≤ X.grad (z-v)^2 ∧
    b.energy ≤ B (z-v)^2
  /-- Nonnegative broken seminorm. -/
  nonneg : ∀ v, 0 ≤ B v
  /-- Second derivative of a strong field. -/
  regular : ∀ z ∈ X.reg, B z ≤ X.hess z
  /-- Subadditivity across the two spaces. -/
  sub : ∀ z ∈ X.reg, ∀ v ∈ E.vel, B (z-v) ≤ B z+B v
  /-- Affine pieces have zero second derivative. -/
  affine : ∀ y ∈ E.vel, PiecePoly mesh 1 (L.value y) → ∀ v ∈ E.vel, B v=B (y-v)
  /-- Elementwise second-derivative inverse inequality for the velocity. -/
  inverse : ∀ v ∈ E.vel, h*B v ≤ A*X.grad v
  /-- Affine approximation of a Dirichlet H² field, before imposing
  discrete solenoidality. -/
  interpolate : ∀ z ∈ X.reg, ∃ y ∈ E.vel, PiecePoly mesh 1 (L.value y) ∧
    X.grad (y-z) ≤ A*h*X.hess z

/-- Fractional polynomial inverse constant. -/
noncomputable def polyCost (r A : ℝ) := brokenCost r A*(1+A)

variable (b : BrokenFields mesh E L B) (d : DifferenceSpaces X L S r A)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) (hh : 0 < h)
include b d hr hh

/-- Subcritical inverse estimate for piecewise polynomials, without
any continuity condition at edges. -/
theorem polynomial_inverse (hv : PiecePoly mesh 6 (L.value v)) :
    v ∈ S.low.space ∧ S.low.size v ≤ polyCost r A*h^(-r)*‖v‖ := by
  obtain ⟨w,he,hm,hi⟩ := b.polynomial _ hv
  have ha := hh.trans_le b.diameter
  have hs : h^2*w.energy ≤ A^2*w.mass := by
    unfold Pieces.energy Pieces.mass
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hi i)
  have hc : w.energy ≤ (A/h*‖v‖)^2 := by
    rw [mul_pow,div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm w.energy]
    exact hs.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  obtain ⟨hw,hk⟩ := broken_norm d.field (Submodule.mem_top (R := ℝ) (x := v)) hr d.vector
    hh b.diameter w he (norm_nonneg _) le_rfl (by positivity) hm hc
  refine ⟨hw,hk.trans_eq ?_⟩
  change brokenCost r A*h^(-r)*(‖v‖+h*(A/h*‖v‖))=_
  unfold polyCost
  field_simp

omit d hr in
/-- Broken second derivatives are controlled after subtracting
the affine interpolant. -/
theorem hessian_control {z : W} (hz : z ∈ X.reg) (hv : v ∈ E.vel) :
    h*B (z-v) ≤ h*X.hess z+A*(A*h*X.hess z+X.grad (z-v)) := by
  obtain ⟨y,hy,hp,hc⟩ := b.interpolate z hz
  have ha := hh.trans_le b.diameter
  have he := X.grad_add _ (X.dir.sub_mem (E.dir hy) (X.regular hz)) _
    (X.dir.sub_mem (X.regular hz) (E.dir hv))
  rw [sub_add_sub_cancel] at he
  have h₁ := (b.sub _ hz _ hv).trans (add_le_add (b.regular _ hz) le_rfl)
  rw [b.affine _ hy hp _ hv] at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ hh.le,b.inverse _ (E.vel.sub_mem hy hv),
    mul_le_mul_of_nonneg_left (he.trans (add_le_add hc le_rfl)) ha.le]

/-- Application of the broken estimate to the gradient of the lift
error, without a discrete solenoidal requirement on the interpolant. -/
theorem gradient_fractional {z : W} (hz : z ∈ X.reg) (hv : v ∈ E.vel) :
    z-v ∈ S.high.space ∧
      S.high.size (z-v) ≤ brokenCost r A*h^(-r)*(X.grad (z-v)+h*B (z-v)) := by
  obtain ⟨w,he,hm,hg⟩ := b.pieces _ hz _ hv
  exact broken_norm d.gradient (X.dir.sub_mem (X.regular hz) (E.dir hv)) hr d.tensor
    hh b.diameter w he (X.grad_nonneg _) le_rfl (b.nonneg _) hm hg

end CNSAV.FEM
