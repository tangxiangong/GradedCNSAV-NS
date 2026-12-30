import CNSAV.PieceDerivative
import CNSAV.BrokenSobolev

/-! Fractional inverse bounds for arbitrary fixed scalar and Euclidean polynomial degrees. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
    {ι : Type*} [Fintype ι] {z : Mass Ω (EuclideanSpace ℝ ι)}
    {hs : strong Ω ≤ bounded Ω}
variable {r : ℝ}

/-- A fixed-degree field has a weak derivative on each open
triangle. The derivative is measured in the operator norm, allowing
any finite set of Euclidean components. -/
theorem fixed_inverse (ref : ReferenceBound ι k C) (hp : Cellwise mesh k (rep z)) :
    ∃ g, CellDerivative mesh z g ∧ (h*‖g‖)^2 ≤ (A*C)^2*‖z‖^2 := by
  obtain ⟨b,he,hm,hi⟩ := fixed_pieces mesh.shape ref hp
  obtain ⟨g,hg,hg'⟩ := derivative_from_pieces he
  refine ⟨g,hg,?_⟩
  rw [mul_pow,hg',← hm,Pieces.mass,Pieces.energy,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hi i)

/-- A positive inverse coefficient for each fixed degree and
component set at a prescribed order. The constant is chosen before
the number, location, and size of all physical triangles. -/
theorem fixed_uniform (Ω : Polygon) (ι : Type*) [Fintype ι] (k : ℕ) (κ : ℝ)
    (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h κ)
      (v : Mass Ω (EuclideanSpace ℝ ι)), Cellwise mesh k (rep v) →
        v ∈ (fractionalClass (EuclideanSpace ℝ ι) (area Ω) r).space ∧
        (fractionalClass (EuclideanSpace ℝ ι) (area Ω) r).size v ≤ C*h^(-r)*‖v‖ := by
  obtain ⟨L,ref⟩ := reference_bound ι k
  obtain ⟨D,hd,hb⟩ := broken_uniform Ω (EuclideanSpace ℝ ι) κ hr
  have hD := zero_lt_one.trans_le hd
  refine ⟨Real.sqrt (D*(1+(κ*L)^2)),by positivity,?_⟩
  intro n h mesh v hp
  obtain ⟨g,hg,hi⟩ := fixed_inverse ref hp
  obtain ⟨hm,he⟩ := hb n h mesh v g hg
  have hh := mesh.pos
  refine ⟨hm,(sq_le_sq₀ ((fractionalClass (EuclideanSpace ℝ ι) (area Ω) r).nonneg v)
    (by positivity)).mp ?_⟩
  rw [cell_weights] at he
  apply he.trans
  conv_rhs => rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (‖v‖^2)) hi) (sq_nonneg (h^(-r)))) hD.le).trans_eq (by ring)

/-- The scalar version of the inverse bound. Use the Euclidean
one-component estimate with its exact mass norm and then contract
the two-point differences by coordinate projection. -/
theorem scalar_uniform (Ω : Polygon) (k : ℕ) (κ : ℝ) (hr : r ∈ Ioo (0:ℝ) (1/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : ℝ) (mesh : Triangulation Ω n h κ)
      (v : Scalar Ω), (∀ i, LocalPoly (mesh.elem i) k (rep v)) →
        v ∈ (fractionalClass ℝ (area Ω) r).space ∧
        (fractionalClass ℝ (area Ω) r).size v ≤ C*h^(-r)*‖v‖ := by
  obtain ⟨C,hc,hg⟩ := fixed_uniform Ω Unit k κ hr
  refine ⟨C,hc,?_⟩
  intro n h mesh v hv
  let y := insertField Ω () v
  have hc' : coord Ω () y=v := by simp [y,coord_insert]
  have hp : Cellwise mesh k (rep y) := by
    rintro i ⟨⟩
    obtain ⟨p,hh,he⟩ := hv i
    have hy := coord_rep y ()
    rw [hc'] at hy
    exact ⟨p,hh,EventuallyEq.trans (ae_restrict_of_ae hy.symm) he⟩
  have hn : ‖y‖=‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,component_pair]
    simp [hc']
  obtain ⟨hm,he⟩ := hg _ _ mesh y hp
  rw [hn] at he
  obtain ⟨hz,hh⟩ := fractional_contract (EuclideanSpace.proj (𝕜 := ℝ) ())
    (fun y => PiLp.norm_apply_le y ()) hm
  change coord Ω () y ∈ _ at hz
  change (fractionalClass ℝ (area Ω) r).size (coord Ω () y) ≤ _ at hh
  rw [hc'] at hz hh
  exact ⟨hz,hh.trans he⟩

end CNSAV.Domain
