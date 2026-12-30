import CNSAV.PhysicalLoad
import CNSAV.HatJump
import CNSAV.PacketSeminorm

/-! Exact assembly of the two initial value problems on every fitted dyadic mesh, including the infinite datum. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}
variable {A : ℝ} {e : Element} {l : Level box A e}

/-- The physical input mesh at subdivision count 2^k. -/
noncomputable def dyadic (k : ℕ) := Tile.mesh (by positivity : 0 < 2^k)

/-- Families of local quadrature formulas, with the degree fixed
before any velocity or pressure test is selected. -/
abbrev Rules {Ω : Polygon} {h κ : ℝ} (mesh : Triangulation Ω m h κ) (n : ℕ) :=
  ∀ i, Quadrature (mesh.elem i) n

/-- Polynomially exact families of formulas exist on any actual mesh. -/
theorem rules_exist {Ω : Polygon} {h κ : ℝ} (mesh : Triangulation Ω m h κ) (n : ℕ) :
    Nonempty (Rules mesh n) :=
  ⟨fun i => Classical.choice (quadrature_exists (mesh.elem i) n)⟩

/-- Both initial loads are assembled exactly at the indicated
polynomial precisions, on both discrete velocity spaces. -/
structure InitialAssembly (l : Level box A e) (k : ℕ) : Prop where
  /-- Agreement of the physical mesh with the experiment. -/
  mesh : l.onMesh (dyadic k)
  /-- Compact stream and all tangential jumps of the background field. -/
  background : HatData
  /-- The two fixed solenoidal velocities and the roughness of the
  infinite series, independently of the number of resolved packets. -/
  admissible : hatVelocity ∈ free box ∧ roughVelocity ∈ free box ∧ roughVelocity ∉ first box ∧
    ∀ r : ℝ, 0 < r → roughVelocity ∉ (fractionalClass Plane (area box) r).space
  /-- All conventional positive orders are excluded, including integer
  orders and fractional orders defined by higher weak derivatives. -/
  rough : ∀ r : ℝ, 0 < r → roughVelocity ∉ (positiveOrder box r).space
  /-- Each normalized packet has an integrable local density, a strictly
  positive common coefficient and the exact scale factor. -/
  packets : ∀ r ∈ Ioo (0:ℝ) (1/2), ∀ n : ℕ,
    IntegrableOn (differences r (term n)) (patchSet n ×ˢ patchSet n) ∧
    0 < profileCost r/‖packet 0‖^2 ∧
    patchEnergy r n (term n)=profileCost r/‖packet 0‖^2*pitch (n+1)^(-2*r)/((n:ℝ)+1)^2
  /-- The actual datum agrees in local energy on a tail whose partial
  sums diverge at every order in the subcritical range. -/
  divergent : ∀ r ∈ Ioo (0:ℝ) (1/2), ∃ j : ℕ, (∀ n, j ≤ n →
    IntegrableOn (differences r roughVelocity) (patchSet n ×ˢ patchSet n) ∧
    patchEnergy r n roughVelocity=patchEnergy r n (term n)) ∧
    Tendsto (fun m => ∑ n ∈ Finset.range m, patchEnergy r (n+j) roughVelocity) atTop atTop
  /-- The two initial problems admit interior quadrature rules. -/
  rules : ∀ n, Nonempty (Rules (dyadic k) n)
  /-- Degree eight suffices for the piecewise linear datum. -/
  hat : ∀ q : Rules (dyadic k) 8, ExactLoad l q (turn hatGradient) hatVelocity
  /-- Degree twelve computes both the finite norm and the infinite load. -/
  critical : ∀ q : Rules (dyadic k) 12,
    (∑ i, (q i).apply (fun z => ‖initialValue k z‖^2))=‖truncateAt hatVelocity k‖^2 ∧
    ExactLoad l q (initialValue k) roughVelocity
  /-- Projection of the tail vanishes exactly on this level. -/
  tail : l.projectTo roughVelocity=l.projectTo (truncateAt hatVelocity k)

/-- All fitted levels with k at least three have these properties.
In particular, integration on the corner cell uses only cubic
velocity moments of the omitted packets. -/
theorem initial_assembly (hk : 3 ≤ k) (h : l.onMesh (dyadic k)) :
    InitialAssembly l k := by
  refine ⟨h,hat_jump,experimental_data,fun _ hr => no_positive_order hr,
    fun _ hr => packet_seminorm hr,
    fun _ hr => (rough_packet_series hr).1,rules_exist _,?_,?_,exact_initial_projection h⟩
  · intro q v _ p hp
    exact hat_load _ (pow_dvd_pow 2 hk) q hp
  · intro q
    obtain ⟨hn,hq⟩ := critical_quadrature hk q
    exact ⟨hn,fun v hv p hp => hq e v (tile_shape h hv) p hp⟩

/-- The two mixed systems assembled from their respective finite
formulas specify exactly the initial velocities of the two runs. -/
theorem InitialAssembly.solves (a : InitialAssembly l k) (st : Stable l.space.pair A)
    (q : Rules (dyadic k) 8) (q' : Rules (dyadic k) 12) (U : l.space.mass) :
    ((∃! P, InitialSystem l q (turn hatGradient) U P) ↔ U=l.projectTo hatVelocity) ∧
    ((∃! P, InitialSystem l q' (initialValue k) U P) ↔ U=l.projectTo roughVelocity) :=
  ⟨(a.hat q).solve a.mesh st U,(a.critical q').2.solve a.mesh st U⟩

end CNSAV.Experiment
