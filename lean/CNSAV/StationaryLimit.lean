import CNSAV.CompactInverse
import CNSAV.MixedPath
import CNSAV.Refinement

/-! The physical stationary inverse is the compact operator norm limit of the discrete stationary solves. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
namespace GalerkinLimit
variable {L : ℕ → Level Ω A e} {w : ∀ n, MixedPath (L n) x}
    {j n : ℕ} {s t u v : ℝ} {y z : Velocity Ω} {U : ℕ → ℝ → Velocity Ω}

/-- Stationary mixed inverse with the embedded result in the original
L² mass space. -/
noncomputable def resolver (l : Level Ω A e) :=
  discrete l.space.identify l.space.mass.subtypeₗᵢ

/-- Finite rank only uses finite dimensionality of the actual kernel. -/
theorem resolver_compact (l : Level Ω A e) : IsCompactOperator (resolver l) :=
  finite_inverse l.space.mass.subtypeₗᵢ.toContinuousLinearMap
    (solve l.space.identify l.space.mass.subtypeₗᵢ)

/-- The stationary Ritz estimates on the given levels imply operator
norm convergence, uniformly over the entire mass unit ball. -/
theorem resolver_limit (p : Refinement L) (h : ∀ n, (L n).Analysis K r) :
    Tendsto (fun n => resolver (L n)) atTop (𝓝 K) := by
  have ht := (p.small.pow 2).const_mul (ritzCost A*A)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro n
  rw [norm_sub_rev]
  exact stationary_norm (h n).mesh.elliptic (h n).mesh.mixed le_rfl

/-- No separate compact embedding of the continuous velocity graph is
assumed. Compactness follows from the mixed approximation itself. -/
theorem inverse_compact (p : Refinement L) (h : ∀ n, (L n).Analysis K r) :
    IsCompactOperator K :=
  isCompactOperator_of_tendsto (resolver_limit p h) (Eventually.of_forall fun _ => resolver_compact _)

/-- Inversion of an embedded stiffness vector returns precisely the
discrete velocity in the mass space. -/
theorem resolver_image (l : Level Ω A e) (z : l.space.mass) :
    resolver l (stokesOperator l.space.identify z)=z := by
  have he := solve_unique l.space.identify l.space.mass.subtypeₗᵢ
    (stokesOperator l.space.identify z) z (l.fixed _).symm
  exact congrArg (fun v : l.space.mass => (v : Velocity Ω)) he

end GalerkinLimit

end CNSAV.Domain
