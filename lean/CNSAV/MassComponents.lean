import CNSAV.MassSpace

/-! Components, columns and trace in the concrete Hilbert spaces.
The tensor norm is the Frobenius norm. No inverse estimate is
involved in these operations. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {ι : Type*} [Fintype ι]

/-- Coordinate projection of a Euclidean-valued square-integrable field. -/
noncomputable def coord (Ω : Polygon) (j : ι) :
    Mass Ω (EuclideanSpace ℝ ι) →ₗ[ℝ] Scalar Ω :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).compLpₗ 2 (area Ω)

/-- Evaluation of a scalar component of the zero extension. -/
theorem coord_rep (v : Mass Ω (EuclideanSpace ℝ ι)) (j : ι) :
    rep (coord Ω j v) =ᵐ[volume] (fun x => rep v x j) :=
  rep_comp (EuclideanSpace.proj (𝕜 := ℝ) j) v

/-- Components are integrable on the plane with the zero convention. -/
theorem coord_integrable (v : Mass Ω (EuclideanSpace ℝ ι)) (j : ι) :
    Integrable (fun x => rep v x j) :=
  (rep_integrable _).congr (coord_rep v j)

/-- Component norm bound with no factor depending on dimension. -/
theorem coord_mass (v : Mass Ω (EuclideanSpace ℝ ι)) (j : ι) : ‖coord Ω j v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j).coeFn_compLp v] with x hx
  change ‖(EuclideanSpace.proj (𝕜 := ℝ) j).compLp v x‖ ≤ _
  rw [hx]
  exact PiLp.norm_apply_le (v x) j

/-- Equality of all L² coordinate projections gives equality of
the Euclidean-valued L² fields. -/
theorem coord_ext {u v : Mass Ω (EuclideanSpace ℝ ι)}
    (he : ∀ j, coord Ω j u=coord Ω j v) : u=v := by
  have ht (j : ι) : (fun x => rep u x j) =ᵐ[volume] (fun x => rep v x j) := by
    have h := coord_rep u j
    rw [he] at h
    exact h.symm.trans (coord_rep _ _)
  apply rep_ext
  filter_upwards [ae_restrict_of_ae (s := Ω.region) (ae_all_iff.mpr ht)] with x hx
  ext j
  exact hx j

/-- The jth column of the weak gradient of a vector field. -/
noncomputable def columnMap (j : Fin 2) : Tensor →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun i => z (i,j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Apply a column projection in the tensor mass space. -/
noncomputable def column (Ω : Polygon) (j : Fin 2) : MatrixField Ω →ₗ[ℝ] Velocity Ω :=
  (columnMap j).compLpₗ 2 (area Ω)

/-- Extracting the ith component of the jth column. -/
theorem coord_column (v : MatrixField Ω) (i j : Fin 2) :
    coord Ω i (column Ω j v)=coord Ω (i,j) v := by
  apply Lp.ext
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLp (column Ω j v),
    (EuclideanSpace.proj (𝕜 := ℝ) (i,j)).coeFn_compLp v,(columnMap j).coeFn_compLp v] with x h₁ h₂ h₃
  change column Ω j v x=columnMap j (v x) at h₃
  rw [h₃] at h₁
  exact h₁.trans h₂.symm

/-- Trace of a 2 by 2 tensor, the sign convention for divergence. -/
noncomputable def trace (Ω : Polygon) : MatrixField Ω →ₗ[ℝ] Scalar Ω :=
  coord Ω ((0,0) : Fin 2 × Fin 2)+coord Ω (1,1)

/-- Uniform norm estimate for the trace. -/
theorem trace_bound (v : MatrixField Ω) : ‖trace Ω v‖ ≤ 2*‖v‖ := by
  rw [trace,LinearMap.add_apply,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (coord_mass _ _) (coord_mass _ _))

end CNSAV.Domain
