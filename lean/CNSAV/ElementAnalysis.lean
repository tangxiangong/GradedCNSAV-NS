import CNSAV.InfSup
import CNSAV.NodalVelocity
import CNSAV.BrokenEnergy

/-! Assemble ordinary, mixed and broken estimates from physical triangles and P₁ interpolation. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {n k : ℕ} {h A κ C : ℝ} {mesh : Triangulation Ω n h A}
variable {e : Element} {hs : strong Ω ≤ bounded Ω} {d : Representation (forms hs)}
    {p : Scalar Ω}
variable {β : ℝ}

/-- Even the coarsest mesh size is bounded by the fixed diameter
of the original physical region. -/
theorem diameter_bound (mesh : Triangulation Ω n h A) : h ≤ Metric.diam Ω.region := by
  obtain ⟨i,he⟩ := mesh.largest
  have hc : (mesh.elem i).cell ⊆ closure Ω.region :=
    mesh.cover ▸ subset_iUnion (fun j => (mesh.elem j).cell) i
  rw [← he]
  conv_rhs => rw [← Metric.diam_closure]
  exact Metric.diam_mono hc Ω.bounded.closure

variable (s : Spaces d.pair (pressure Ω) (coords Ω) mesh e)
    (geom : Geometry mesh κ C) (a : VelocityInterpolation mesh)
include s geom a

/-- The two mixed approximations, normalized inf-sup and discrete
inverse inequality required for the full-load Stokes lifting argument. -/
theorem mixed_estimates (b : ScalarInterpolation mesh)
    (inf : InfSup mesh e β) (hb : 0 < β) (ha : 2 ≤ A*β) (pc : Poincare Ω A) :
    MeshEstimates d.pair (pressure Ω) h A := by
  refine ⟨⟨?_,(b.normalized s).1⟩,mesh.pos,inf.stable hb ha pc s,?_⟩
  · intro z hz
    obtain ⟨y,hy,hn,he⟩ := a _ hz
    refine ⟨y,s.affine hy hn.affine,?_⟩
    change ‖grad Ω (z-y)‖ ≤ _
    rw [map_sub,norm_sub_rev,← map_sub]
    exact he
  · intro v
    rw [← d.pair.gradient,← d.mass.subtypeₗᵢ.norm_map v]
    exact gradient_inverse geom (dir_first _ (d.pair.conforming v))
      ((s.cubic (d.pair.member v)).mono (by decide))

/-- All ingredients of the broken-to-global fractional argument.
The Hessian is the weak interior differential on the given mesh. -/
theorem broken_fields (ha : Metric.diam Ω.region ≤ A) :
    BrokenFields mesh d.pair (coords Ω) (brokenHessian mesh) := by
  refine ⟨(diameter_bound mesh).trans ha,?_,?_,fun _ => norm_nonneg _,
    fun _ hz => strong_hessian mesh hz,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨b,he,hm,hi⟩ := polynomial_pieces (z := v) geom geom.reference.vector hv
    exact ⟨b,he,hm.le,hi⟩
  · intro z hz v hv
    exact difference_pieces geom hz (dir_first _ (d.pair.dir hv)) (s.cubic hv)
  · intro z _ v _
    rw [brokenHessian,map_sub,map_sub]
    exact norm_sub_le _ _
  · intro y hy hp v _
    exact affine_sub (dir_first _ (d.pair.dir hy)) hp v
  · intro v hv
    exact (polynomial_hessian geom (dir_first _ (d.pair.dir hv)) (s.cubic hv)).2
  · intro z hz
    obtain ⟨y,hy,hn,he⟩ := a _ hz
    exact ⟨y,s.affine hy hn.affine,hn.affine,he⟩

end CNSAV.Domain
