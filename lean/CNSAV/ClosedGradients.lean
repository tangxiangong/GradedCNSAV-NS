import CNSAV.ScalarClosed
import CNSAV.VariationalStokes

/-! Closed range for the ordinary scalar gradient and vector Poincaré via scalar Dirichlet regularity. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ}

/-- The normalized gradient range is closed in L² by the mean-zero
Poincaré bound and closedness of the distributional graph. -/
theorem MeanPoincare.closed (a : MeanPoincare Ω A)
    (hu : u ∈ (gradients Ω).topologicalClosure) : u ∈ gradients Ω := by
  obtain ⟨v,hv,he⟩ := mem_closure_iff_seq_limit.mp
    (show u ∈ closure (gradients Ω : Set _) from hu)
  have h (n : ℕ) : ∃ q ∈ (pressure Ω).space, gradQ Ω q=v n := by
    obtain ⟨p,hp,hp'⟩ := hv n
    obtain ⟨q,hq,hq'⟩ := normalize hp
    exact ⟨q,hq,hq'.trans hp'⟩
  choose p hp hg using h
  have h₁ : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hA : 0 < |A|+1 := by positivity
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp he.cauchySeq (ε/(|A|+1)) (by positivity)
    refine ⟨N,fun i hi j hj => ?_⟩
    have hh := (lt_div_iff₀ hA).mp (hN i hi j hj)
    have hm : ‖p i-p j‖+‖gradQ Ω (p i-p j)‖ ≤ A*‖gradQ Ω (p i-p j)‖ :=
      a _ ((pressure Ω).space.sub_mem (hp i) (hp j))
    rw [map_sub,hg,hg] at hm
    rw [dist_eq_norm] at hh ⊢
    linarith only [hm,hh,norm_nonneg (v i-v j),
      mul_le_mul_of_nonneg_right (le_abs_self A) (norm_nonneg (v i-v j))]
  obtain ⟨q,hq⟩ := cauchySeq_tendsto_of_complete h₁
  have hd := ScalarGrad.limit (b := false) (fun n =>
    (scalarGradient Ω false).spec (hp n).1) hq (he.congr fun n => (hg n).symm)
  exact ⟨q,⟨_,hd⟩,(scalarGradient Ω false).eval hd⟩

/-- The squared gradient norm is the sum of its two row norms,
with the same convention for the homogeneous trace. -/
theorem gradient_rows (hu : u ∈ dir Ω) :
    (∀ i : Fin 2, coord Ω i u ∈ scalarFirst Ω true) ∧
    ‖grad Ω u‖^2=∑ i : Fin 2, ‖gradQ Ω (coord Ω i u)‖^2 := by
  obtain ⟨G,hg⟩ := hu
  have h (i : Fin 2) := hg.component i
  refine ⟨fun i => ⟨_,h i⟩,?_⟩
  have he := (vectorGradient Ω false).eval hg.interior
  have hh (i : Fin 2) : gradQ Ω (coord Ω i u)=
      assemble (fun j : Fin 2 => coord Ω (i,j) G) :=
    (scalarGradient Ω false).eval (fun j => (h i j).interior)
  rw [show grad Ω u=G from he]
  simp_rw [hh,← real_inner_self_eq_norm_sq]
  rw [component_pair]
  simp_rw [component_pair (assemble _),coord_assemble]
  rw [Fintype.sum_prod_type]

/-- Componentwise lifting gives the vector estimate with exactly
the scalar constant. -/
theorem DirichletPoisson.velocity (a : DirichletPoisson Ω A) (ha : 0 ≤ A) :
    Poincare Ω A := by
  intro v hv
  obtain ⟨hc,he⟩ := gradient_rows hv
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq,component_pair,mul_pow,he,Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [real_inner_self_eq_norm_sq,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (a.poincare (hc i)) _

end CNSAV.Domain
