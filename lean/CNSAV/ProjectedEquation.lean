import CNSAV.StrongStokes
import CNSAV.NavierStokes
import CNSAV.ConvexMean

/-! Equivalence of the projected and pressure equations at positive times. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {A : ℝ} {x y z : Velocity Ω} {K : Velocity Ω →L[ℝ] Velocity Ω}
variable {T s : ℝ} {f : ℝ → Velocity Ω}

/-- The derivative of a solenoidal trajectory remains solenoidal
at every interior point, by differentiating its projection. -/
theorem Solution.derivative_free (a : Solution x T f) (hd : TraceDensity Ω)
    (hs : s ∈ Ioo 0 T) (h : HasDerivAt f y s) : y ∈ free Ω := by
  have h₁ : HasDerivAt (fun t => helm Ω (f t)) (helm Ω y) s :=
    by simpa using (hasDerivAt_const s (helm Ω)).clm_apply h
  apply helm_fixed.mp
  exact h₁.unique (h.congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact helm_fixed.mpr (a.solenoidal hd (Ioo_subset_Ioc_self ht))))

/-- The Stokes domain is dense in the solenoidal subspace.
The same approximation controls every L² residual. -/
theorem domain_dense (hu : u ∈ free Ω) :
    ∃ z : ℕ → Velocity Ω, (∀ n, z n ∈ stokesDomain Ω) ∧ Tendsto z atTop (𝓝 u) := by
  choose z hz hs he using fun n => solenoidal_density Ω u (helm_fixed.mpr hu) _ (radiusSeq_pos n)
  refine ⟨z,fun n => ⟨core_strong _ (hz n),helm_fixed.mp (hs n)⟩,?_⟩
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_
    (tendsto_nhds_of_tendsto_nhdsWithin radiusSeq_limit))
  intro n
  rw [dist_comm,dist_eq_norm]
  exact he n

/-- A mass residual annihilating all solenoidal no-slip tests
has zero Helmholtz projection by the density of the strong domain. -/
theorem residual_zero (h : ∀ v ∈ dir Ω, v ∈ free Ω → ⟪x,v⟫=0) : helm Ω x=0 := by
  obtain ⟨z,hz,ht⟩ := domain_dense (helm_mem x)
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [helm_symmetric,helm_idem]
  exact tendsto_nhds_unique (tendsto_const_nhds.inner ht)
    (tendsto_const_nhds.congr fun n => (h _ (hz n).1.1 (hz n).2).symm)

variable (a : Solution x T f)
include a

/-- Positive-time strong derivative and the unprojected pressure
residual. No derivative at the rough endpoint is needed. -/
theorem Solution.residual (hs : s ∈ Ioo 0 T) :
    ∃ y, HasDerivAt f y s ∧
      helm Ω (laplace Ω (f s)-y-advect Ω (f s) (f s))=0 := by
  obtain ⟨y,hy,he⟩ := a.equation s hs
  refine ⟨y,hy,residual_zero ?_⟩
  intro v hv hf
  have h := he _ hv (free_div hv hf)
  rw [laplace_parts (trace_density Ω) (a.regular s (Ioo_subset_Ioc_self hs)) hv,inner_neg_left] at h
  rw [inner_sub_left,inner_sub_left]
  linarith only [h]

/-- The projected Navier–Stokes equation with Stokes operator PΔ. -/
theorem Solution.projected (hs : s ∈ Ioo 0 T) :
    HasDerivAt f (stokes Ω (f s)-helm Ω (advect Ω (f s) (f s))) s := by
  obtain ⟨y,hy,he⟩ := a.residual hs
  rw [map_sub,map_sub,helm_fixed.mpr (a.derivative_free (trace_density Ω) hs hy),sub_right_comm,
    sub_eq_zero] at he
  change HasDerivAt f (helm Ω (laplace Ω (f s))-_ ) s
  rwa [he]

/-- Restore a normalized H¹ pressure on each positive time slice
from the same solution, using the mass Helmholtz decomposition. -/
theorem Solution.momentum (hs : s ∈ Ioo 0 T) :
    ∃ y, HasDerivAt f y s ∧ ∃ q ∈ (pressure Ω).space,
      y+advect Ω (f s) (f s)-laplace Ω (f s)+gradQ Ω q=0 := by
  obtain ⟨y,hy,he⟩ := a.residual hs
  obtain ⟨q,hq,h,_⟩ := (potential Ω).decompose (trace_density Ω) (laplace Ω (f s)-y-advect Ω (f s) (f s))
  rw [he,zero_add] at h
  refine ⟨y,hy,q,hq,?_⟩
  rw [← h]
  abel

end CNSAV.Domain
