import CNSAV.Directional

/-! Second derivatives of a strong velocity computed one column at a time. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}

/-- Insert a vector into column j of an otherwise zero matrix. -/
noncomputable def injectColumn (j : Fin 2) : Plane →L[ℝ] Tensor :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun p : Fin 2 × Fin 2 => if p.2=j then x p.1 else 0)
      map_add' := by intro x y; ext ⟨i,k⟩; by_cases hk : k=j <;> simp [hk]
      map_smul' := by intro a x; ext ⟨i,k⟩; by_cases hk : k=j <;> simp [hk] }

/-- Coordinates of a single inserted column. -/
theorem injectColumn_entry (x : Plane) (j i k : Fin 2) :
    injectColumn j x (i,k)=if k=j then x i else 0 := rfl

/-- Column insertion is isometric for the Euclidean tensor norm. -/
theorem injectColumn_norm (j : Fin 2) (x : Plane) : ‖injectColumn j x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single j]
  · simp [injectColumn_entry]
  · intro k _ hk
    simp [injectColumn_entry,hk]
  · simp

/-- Place the unflattened weak derivative in one column. -/
noncomputable def liftColumn (j : Fin 2) : Tensor →L[ℝ] Plane →L[ℝ] Tensor :=
  ((ContinuousLinearMap.compL ℝ Plane Plane Tensor) (injectColumn j)).comp action.flip

/-- The mass norm of a lifted column is bounded by the Frobenius
mass of the corresponding vector gradient. -/
theorem liftColumn_mass (j : Fin 2) (g : MatrixField Ω) :
    ‖(liftColumn j).compLp g‖ ≤ ‖g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(liftColumn j).coeFn_compLp g] with x hx
  rw [hx]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖injectColumn j (multiply z (g x))‖ ≤ _
  rw [injectColumn_norm,mul_comm]
  exact multiply_bound _ _

/-- The inserted column has exactly the lifted weak derivative. -/
theorem column_cell (mesh : Triangulation Ω n h A) (hu : u ∈ first Ω) (j : Fin 2) :
    CellDerivative mesh ((injectColumn j).compLp u) ((liftColumn j).compLp (grad Ω u)) := by
  have h : WeakDerivative Ω.region (fun x => injectColumn j (rep u x))
      (fun x => liftColumn j (rep (grad Ω u) x)) := by
    apply weak_iff.mpr
    intro φ hp v
    have h₁ := ((action v).integrable_comp (rep_integrable (grad Ω u))).locallyIntegrable
      |>.integrable_smul_left_of_hasCompactSupport hp.1.continuous hp.2.1
    have h₂ := (rep_integrable u).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      ((hp.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := v)))
      (hp.2.1.fderiv_apply ℝ v)
    have he := congrArg (injectColumn j) (weak_iff.mp (gradient_weak hu) _ hp v)
    change injectColumn j (∫ x, φ x • action v (rep (grad Ω u) x))=_ at he
    rw [map_neg,← (injectColumn j).integral_comp_comm h₁,
      ← (injectColumn j).integral_comp_comm h₂] at he
    simp only [map_smul] at he
    exact he
  exact fun i => (h.restrict (mesh.inside i)).congr
    (ae_restrict_of_ae (rep_comp _ _).symm) (ae_restrict_of_ae (rep_comp _ _).symm)

/-- Recombine the two projected columns for any base measure. -/
theorem column_identity {μ : Measure Plane} (g : Lp Tensor 2 μ) :
    (injectColumn 0).compLp ((columnMap 0).compLp g)+
      (injectColumn 1).compLp ((columnMap 1).compLp g)=g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add ((injectColumn 0).compLp ((columnMap 0).compLp g))
    ((injectColumn 1).compLp ((columnMap 1).compLp g)),
    (injectColumn 0).coeFn_compLp ((columnMap 0).compLp g),
    (injectColumn 1).coeFn_compLp ((columnMap 1).compLp g),
    (columnMap 0).coeFn_compLp g,(columnMap 1).coeFn_compLp g] with x he h₁ h₂ h₃ h₄
  rw [he,Pi.add_apply,h₁,h₂,h₃,h₄]
  ext ⟨i,j⟩
  fin_cases j <;> simp [injectColumn_entry] <;> rfl

/-- Recombine the two projected columns of a tensor mass field. -/
theorem columns_sum (g : MatrixField Ω) :
    (injectColumn 0).compLp (column Ω 0 g)+(injectColumn 1).compLp (column Ω 1 g)=g :=
  column_identity g

end CNSAV.Domain
