import CNSAV.TensorAction

/-! Pointwise tensor products and ordinary Hölder bounds for the two spatial loads. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r s ε t : ℝ} {D K : Velocity Ω →L[ℝ] Velocity Ω}
    {hs : strong Ω ≤ bounded Ω}

/-- The product of two fields at indices r and s has index r+s.
The statement includes an L∞ factor. -/
theorem index_product (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ENNReal.HolderTriple (index r) (index s) (index (r+s)) := by
  rw [ENNReal.holderTriple_iff,index,index,index,
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num)),
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num)),
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num)),
    ← ENNReal.add_div,ENNReal.ofReal_add hr hs]

/-- Hölder with the exact index for the product, without requiring
that the product belong to L². -/
theorem product_norm {E F Y : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup Y] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {x : Mass Ω E} {y : Mass Ω F}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : x ∈ finiteAt Ω E r) (hy : y ∈ finiteAt Ω F s)
    (B : E → F → Y) (hc : Continuous (Function.uncurry B))
    (hb : ∀ x y, ‖B x y‖ ≤ ‖x‖*‖y‖) :
    MemLp (fun z => B (x z) (y z)) (index (r+s)) (area Ω) ∧
    (eLpNorm (fun z => B (x z) (y z)) (index (r+s)) (area Ω)).toReal ≤
      normAt r x*normAt s y := by
  letI := index_product hr hs
  have ha := finiteAt_iff.mp hx
  have hd := finiteAt_iff.mp hy
  have h := eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
    (p := index r) (q := index s) (r := index (r+s)) ha.1 hd.1 B 1
    (Eventually.of_forall fun z => by simpa using hb (x z) (y z))
  simp only [ENNReal.coe_one,one_mul] at h
  have ht := ENNReal.mul_lt_top ha.2 hd.2
  refine ⟨⟨hc.comp_aestronglyMeasurable (ha.1.prodMk hd.1),h.trans_lt ht⟩,?_⟩
  rw [normAt,normAt,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono ht.ne h

/-- Outer product with the transported field first and the advector
second, so that the divergence is taken by rows. -/
noncomputable def outer (x y : Plane) : Tensor :=
  WithLp.toLp 2 (fun k => x k.1*y k.2)

/-- The Frobenius norm of a rank-one product is the product of norms. -/
theorem outer_norm (x y : Plane) : ‖outer x y‖=‖x‖*‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have h (i j : Fin 2) : outer x y (i,j)=x i*y j := rfl
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,h,Real.norm_eq_abs,sq_abs]
  ring

/-- The Frobenius pairing implements the advective contraction. -/
theorem outer_inner (x y : Plane) (G : Tensor) :
    ⟪outer x y,G⟫=⟪multiply y G,x⟫ := by
  simp [outer,multiply,PiLp.inner_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

/-- The product varies continuously in both velocity arguments. -/
theorem outer_continuous : Continuous (Function.uncurry outer) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 × Fin 2 => ℝ)).comp
    (show Continuous (fun z : Plane × Plane => WithLp.ofLp (outer z.1 z.2)) from ?_)
  apply continuous_pi
  intro k
  change Continuous (fun z : Plane × Plane => z.1 k.1*z.2 k.2)
  fun_prop

end CNSAV.Domain
