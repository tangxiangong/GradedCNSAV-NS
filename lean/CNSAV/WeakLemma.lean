import CNSAV.ClosedGradients
import CNSAV.CompactStreams
import CNSAV.InteriorDensity

/-! The weak Poincaré lemma on the physical polygon from closed range and smooth solenoidal approximation. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {φ ψ : Plane → ℝ} {f k : Plane → Plane}
variable {A : ℝ}

/-- Curl-free mass fields annihilate all solenoidal fields, by
compact stream functions and the strong mass limit. -/
theorem CurlFree.orthogonal (h : CurlFree u)
    (dense : TestDense (helm Ω) (core Ω Plane)) (hv : v ∈ free Ω) : ⟪u,v⟫=0 := by
  choose z hz hs he using fun n => dense v (helm_fixed.mpr hv) _ (radiusSeq_pos n)
  have eq (n : ℕ) : ⟪u,z n⟫=0 := by
    obtain ⟨φ,hφ,he⟩ := compact_stream (hz n) (helm_fixed.mp (hs n))
    rw [← he,h _ hφ]
  have ht : Tendsto z atTop (𝓝 v) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
      (tendsto_nhds_of_tendsto_nhdsWithin radiusSeq_limit))
    intro n
    rw [dist_comm,dist_eq_norm]
    exact he n
  exact tendsto_nhds_unique (tendsto_const_nhds.inner ht)
    (tendsto_const_nhds.congr fun n => (eq n).symm)

/-- The ordinary mean-zero scalar Poincaré inequality and density
give a weak scalar potential for every distributionally curl-free L²
field. There is no velocity trace assumption. -/
theorem MeanPoincare.potential (a : MeanPoincare Ω A)
    (dense : TestDense (helm Ω) (core Ω Plane)) : PotentialLemma Ω := by
  intro u hu
  have h : u ∈ (gradients Ω).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal']
    exact fun _ hv => hu.orthogonal dense hv
  obtain ⟨p,hp,rfl⟩ := a.closed h
  exact ⟨p,(scalarGradient Ω false).spec hp⟩

end CNSAV.Domain
