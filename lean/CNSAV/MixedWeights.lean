import CNSAV.RedSamples
import CNSAV.VertexValues

/-! Barycentric decomposition of scalar and vector affine interpolants on an arbitrary physical element. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {x y z c : Plane} {φ : Plane → ℝ} {f : Plane → Plane}
    {s t a C : ℝ} {p q : Scalar Ω} {u v : Velocity Ω} {B : Radii Ω}
variable {n : ℕ} {h A κ : ℝ} {mesh : Triangulation Ω n h A}
    {T U : Triangle} {i j : Fin n} {ψ : Plane → ℝ} {r d M : ℝ}
    {b g w : Plane} {e : Element} {k : Plane → ℝ}
namespace Mixed
open Fan
variable {l m r₁ : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Plane → ℝ} {p₀ : Plane}

/-- Indexed physical nodes of a triangle, in its own affine frame. -/
noncomputable def node (T : Triangle) (i : Fin 3) := T.map (Red.vertex i)

/-- Physical nodes are distinct even in a reflected frame. -/
theorem node_inj (T : Triangle) : Function.Injective (node T) := Red.corner_inj _

/-- The indexed vertices exhaust the physical generating set. -/
theorem node_range (T : Triangle) : range (node T)=T.map '' vertices := by
  rw [← Red.vertex_range,← range_comp]
  rfl

/-- Each node belongs to its closed cell. -/
theorem node_mem (T : Triangle) (i : Fin 3) : node T i ∈ T.cell :=
  vertex_mem ⟨_,Red.vertex_valid i,rfl⟩

/-- Barycentric weights relative to the indexed physical nodes. -/
noncomputable def bary (T : Triangle) (i : Fin 3) (x : Plane) :=
  if i=0 then 1-T.coordinate 0 x-T.coordinate 1 x else
    if i=1 then T.coordinate 0 x else T.coordinate 1 x

/-- The weights sum to one on the entire affine plane. -/
theorem partition (T : Triangle) (x : Plane) : ∑ i, bary T i x=1 := by
  norm_num [Fin.sum_univ_succ,bary,show (2 : Fin 3) ≠ 1 by decide]

/-- Physical barycentric components lie in the unit interval on a closed cell. -/
theorem interval (hx : x ∈ T.cell) (i : Fin 3) : bary T i x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨hz,hu,hv⟩ := (reference_iff _).mp hz
  fin_cases i <;> norm_num [bary,Triangle.coordinate,Triangle.map] <;>
    constructor <;> linarith

/-- Exact expansion of a nodal interpolant in any real normed space. -/
theorem expansion (T : Triangle) (data : Plane → E) (x : Plane) :
    T.interpolate data x=∑ i, bary T i x • data (node T i) := by
  have e₀ : node T 0=T.origin := by
    change T.map 0=T.origin
    simp [Triangle.map]
  have e₁ : node T 1=T.map (axis 0) := rfl
  have e₂ : node T 2=T.map (axis 1) := rfl
  norm_num [Fin.sum_univ_succ,bary,show (2 : Fin 3) ≠ 1 by decide,e₀,e₁,e₂,Triangle.interpolate,Triangle.vertexSlope,
    Triangle.coordinate,ContinuousLinearMap.smulRight_apply]
  module

/-- The affine nodal function with prescribed value one at p and zero at all other nodes. -/
noncomputable def hat (p : Plane) (x : Plane) : ℝ := by
  classical
  exact if x=p then 1 else 0

/-- Local evaluation of the hat at one of the three vertices. -/
theorem hat_local (T : Triangle) (i : Fin 3) (x : Plane) :
    T.interpolate (hat (node T i)) x=bary T i x := by
  rw [expansion,Finset.sum_eq_single i]
  · simp [hat]
  · intro j _ hij
    simp [hat,(node_inj T).ne hij]
  · simp

/-- A hat associated to a vertex outside this element vanishes on the element. -/
theorem hat_out (hp : p₀ ∉ range (node T)) (x : Plane) : T.interpolate (hat p₀) x=0 := by
  rw [expansion]
  exact Finset.sum_eq_zero fun i _ => by simp [hat,show node T i ≠ p₀ from fun h => hp ⟨i,h⟩]

end Mixed

end CNSAV.Domain
