import CNSAV.LoadQuadrature
import CNSAV.TruncatedField

/-! Degree-eight hat loads and degree-twelve exact finite loads for the fixed rough velocity. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}

variable {e : Element}

/-- The degree-eight cell sum is the physical hat load for any
test from either finite element pair on every fitted mesh. -/
theorem hat_load {v : Velocity box} (hm : 0 < m) (hf : 8 ∣ m)
    (q : ∀ i, Quadrature ((Tile.mesh hm).elem i) 8)
    {p : Fin (2*m^2) → Plane → Plane} (hp : Pieces (Tile.mesh hm) v 3 p) :
    (∑ i, (q i).apply (fun z => ⟪turn hatGradient z,p i z⟫))=⟪hatVelocity,v⟫ := by
  have he : rep hatVelocity =ᵐ[area box] turn hatGradient :=
    EventuallyEq.trans (ae_restrict_of_ae hat_exists.choose_spec.velocity)
      (indicator_ae_eq_restrict box.isOpen.measurableSet)
  have h := field_pieces (mesh := Tile.mesh hm) he (k := 1)
    (fun i => hat_velocity_degree hf (Tile.enumerate m i))
  exact load_integral q h hp (by decide)

/-- The degree-twelve cell sums compute the norm of the finite
function and the load of the full infinite datum. -/
theorem critical_quadrature (hk : 3 ≤ k)
    (q : ∀ i, Quadrature ((Tile.mesh (by positivity : 0 < 2^k)).elem i) 12) :
    let mesh := Tile.mesh (by positivity : 0 < 2^k)
    (∑ i, (q i).apply (fun z => ‖initialValue k z‖^2))=‖truncateAt hatVelocity k‖^2 ∧
      ∀ (e : Element) (v : Velocity box), VelocityShape mesh e (rep v) →
      ∀ p, Pieces mesh v 3 p →
        (∑ i, (q i).apply (fun z => ⟪initialValue k z,p i z⟫))=⟪roughVelocity,v⟫ := by
  let mesh := Tile.mesh (by positivity : 0 < 2^k)
  have h := field_pieces (mesh := mesh) (initial_representative k) (k := 5)
    (fun i => initial_degree hk (Tile.enumerate _ i))
  refine ⟨square_integral q h (by decide),?_⟩
  intro e v hv p hp
  have hc : CornerCubic k v := by
    obtain ⟨i,hi⟩ := Tile.listed (by positivity : 0 < 2^k) (corner k)
    intro j
    rw [← hi]
    exact hv.cubic i j
  exact (load_integral q h hp (by decide)).trans (exact_load hc hatVelocity).symm

end CNSAV.Experiment
