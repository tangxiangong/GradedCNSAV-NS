import CNSAV.SlantedCell

/-! Open and closed parameter domains with their finite convex-hull descriptions. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}

/-- Parameter vertices in the order around the perimeter. -/
noncomputable def corners : Finset Plane :=
  {0,axis 0,axis 0+axis 1,axis 1}

/-- The closed square used as the reference domain. -/
def unitSquare : Set Plane := convexHull ℝ (corners : Set Plane)

/-- Coordinate characterization of the parameter square. -/
theorem square_iff (x : Plane) :
    x ∈ unitSquare ↔ x 0 ∈ Icc (0:ℝ) 1 ∧ x 1 ∈ Icc (0:ℝ) 1 := by
  constructor
  · have h (i : Fin 2) : Convex ℝ {z : Plane | z i ∈ Icc (0:ℝ) 1} :=
      (convex_Icc _ _).linear_preimage (EuclideanSpace.proj i).toLinearMap
    have he (i : Fin 2) : (corners : Set Plane) ⊆ {z : Plane | z i ∈ Icc (0:ℝ) 1} := by
      fin_cases i <;> simp [corners,insert_subset_iff,axis]
    exact fun hx => ⟨convexHull_min (he 0) (h 0) hx,convexHull_min (he 1) (h 1) hx⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    have h₀ := sub_nonneg.mpr b
    have h₁ := sub_nonneg.mpr d
    apply mem_convexHull_of_exists_fintype
      ![(1-x 0)*(1-x 1),x 0*(1-x 1),x 0*x 1,(1-x 0)*x 1]
      ![(0:Plane),axis 0,axis 0+axis 1,axis 1]
    · intro i
      fin_cases i <;> simp <;> positivity
    · simp [Fin.sum_univ_succ]; ring
    · intro i
      fin_cases i <;> simp [corners]
    · ext i
      fin_cases i <;> simp [Fin.sum_univ_succ,axis] <;> ring

/-- Compactness follows from the actual finite set of vertices. -/
theorem square_compact : IsCompact unitSquare :=
  corners.finite_toSet.isCompact_convexHull

/-- Open-square inequalities characterize precisely its interior. -/
theorem square_open (x : Plane) :
    x ∈ interior unitSquare ↔ x 0 ∈ Ioo (0:ℝ) 1 ∧ x 1 ∈ Ioo (0:ℝ) 1 := by
  constructor
  · intro hx
    obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have h (i : Fin 2) : x-(r/2) • axis i ∈ unitSquare ∧ x+(r/2) • axis i ∈ unitSquare := by
      constructor <;> apply hi <;>
        simp [Metric.mem_ball,dist_eq_norm,norm_smul,axis,EuclideanSpace.norm_single,
          Real.norm_of_nonneg (half_pos hr).le,half_lt_self hr]
    have a := (square_iff _).mp (h 0).1 |>.1.1
    have b := (square_iff _).mp (h 0).2 |>.1.2
    have c := (square_iff _).mp (h 1).1 |>.2.1
    have d := (square_iff _).mp (h 1).2 |>.2.2
    simp [axis] at a b c d
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · have ho (i : Fin 2) : IsOpen {z : Plane | z i ∈ Ioo (0:ℝ) 1} :=
      isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
    intro hx
    exact interior_maximal (fun z hz => (square_iff z).mpr
      ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩) ((ho 0).inter (ho 1)) hx

end CNSAV.Experiment
