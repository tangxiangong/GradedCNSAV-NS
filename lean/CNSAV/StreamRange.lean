import CNSAV.ConvexMean
import CNSAV.DirichletShift

/-! Existence and uniqueness of the zero-trace stream of a solenoidal mass field. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}

/-- Two rotations give minus the identity on the mass space. -/
theorem rotation_twice (v : Velocity Ω) : rotation Ω (rotation Ω v)= -v := by
  apply coord_ext
  intro i
  fin_cases i <;> simp [rotation_zero,rotation_one]

/-- Scalar stream velocities as a linear space. Zero trace is
encoded through the weak derivatives of the zero extension. -/
noncomputable def curls (Ω : Polygon) :=
  (scalarFirst Ω true).map ((rotation Ω).comp (gradQ Ω))

/-- Dirichlet Poincaré makes the mass limit of stream velocities
a stream velocity. -/
theorem curl_closed (hv : v ∈ (curls Ω).topologicalClosure) :
    v ∈ curls Ω := by
  obtain ⟨y,hy,h⟩ := mem_closure_iff_seq_limit.mp (show v ∈ closure (curls Ω : Set _) from hv)
  have hq (n : ℕ) : ∃ q ∈ scalarFirst Ω true, rotation Ω (gradQ Ω q)=y n := hy n
  choose z hz he using hq
  have hg : Tendsto (fun n => gradQ Ω (z n)) atTop (𝓝 (-(rotation Ω v))) := by
    have hc : Continuous (rotation Ω) := ((rotation Ω).mkContinuous 1
      (fun u => (rotation_mass u).le.trans_eq (one_mul _).symm)).continuous
    refine ((hc.tendsto _).comp h).neg.congr fun n => ?_
    change -(rotation Ω (y n))=_
    rw [← he,rotation_twice,neg_neg]
  have hs : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let A := 1+Metric.diam Ω.region
    have hA : 0 < |A|+1 := by positivity
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq (ε/(|A|+1)) (by positivity)
    refine ⟨N,fun i hi j hj => ?_⟩
    have h₁ := (lt_div_iff₀ hA).mp (hN i hi j hj)
    have h₂ := scalar_poincare ((scalarFirst Ω true).sub_mem (hz i) (hz j))
    dsimp only at h₁
    rw [dist_eq_norm] at h₁ ⊢
    rw [map_sub] at h₂
    exact h₂.trans_lt ((mul_le_mul_of_nonneg_right ((le_abs_self A).trans
      (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)).trans_lt
        (by rwa [mul_comm]))
  obtain ⟨q,hz'⟩ := cauchySeq_tendsto_of_complete hs
  have hh := ScalarGrad.limit (fun n => scalar_trace (hz n)) hz' hg
  have eq : gradQ Ω q= -rotation Ω v :=
    (scalarGradient Ω false).eval (fun j => (hh j).interior)
  exact ⟨q,⟨_,hh⟩,by rw [LinearMap.comp_apply,eq,map_neg,rotation_twice,neg_neg]⟩

/-- On a simply connected polygon every free L² field comes from
a unique zero-boundary stream, even with no velocity trace. -/
theorem stream_exists (hv : v ∈ free Ω) :
    ∃! q, q ∈ scalarFirst Ω true ∧ rotation Ω (gradQ Ω q)=v := by
  have h : v ∈ (curls Ω).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
    intro y hy
    have hc : CurlFree y := by
      intro φ hφ
      rw [real_inner_comm]
      have hg : hφ.mass ∈ scalarFirst Ω true := ⟨_,hφ.scalar_grad true⟩
      exact (Submodule.mem_orthogonal _ _).mp hy _ ⟨hφ.mass,hg,rfl⟩
    obtain ⟨q,hq⟩ := potential Ω y hc
    rw [real_inner_comm,← (scalarGradient Ω false).eval hq]
    exact free_iff.mp hv _ ⟨_,hq⟩
  obtain ⟨q,hq,he⟩ := curl_closed h
  change rotation Ω (gradQ Ω q)=v at he
  refine ⟨q,⟨hq,he⟩,?_⟩
  rintro z ⟨hz,hz'⟩
  have h₁ := scalar_poincare ((scalarFirst Ω true).sub_mem hz hq)
  rw [← rotation_mass,map_sub (gradQ Ω),map_sub,hz',he,sub_self,norm_zero,mul_zero] at h₁
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h₁)

end CNSAV.Domain
