import CNSAV.HatVelocity
import CNSAV.PatchCover
import CNSAV.LevelAnalysis

/-! Exact tail cancellation and equality of the projected physical initial velocities. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}
variable {D : Tile (2^k)}

/-- A field is cubic on the one corner triangle. No hypothesis is
imposed on the field away from the corner. -/
def CornerCubic (k : ℕ) (v : Velocity box) :=
  ∀ j, LocalPoly (corner k).triangle 3 (fun z => rep v z j)

/-- All omitted physical packets annihilate the same corner test. -/
theorem tail_load (hk : k ≤ n) (hv : CornerCubic k v) :
    ⟪term n,v⟫=0 := by
  choose p hp he using hv
  let f (x : Plane) : Plane := WithLp.toLp 2 (fun j => p j x)
  have hf : PolyField 3 f := fun j => hp j
  have hh : rep v =ᵐ[volume.restrict (patchSet n)] f := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (tail_corner hk))
      (ae_all_iff.mpr he)] with x hx
    ext j
    exact hx j
  rw [term,real_inner_smul_left,(packet_stream n).pair isOpen_interior.measurableSet]
  have h₁ : (∫ z in patchSet n, ⟪curlBubble (patch n) z,rep v z⟫)=0 :=
    (integral_congr_ae (hh.mono fun z hz => congrArg
      (fun y => ⟪curlBubble (patch n) z,y⟫) hz)).trans (bubble_cubic _ hf)
  rw [h₁,mul_zero]

/-- Truncation is exact against every such test. The proof goes
through the strong mass limit. -/
theorem exact_load (hv : CornerCubic k v) (u : Velocity box) :
    ⟪critical u,v⟫=⟪truncateAt u k,v⟫ := by
  refine tendsto_nhds_unique ((truncate_limit u).inner tendsto_const_nhds)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop k] with n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    change ⟪truncateAt u k,v⟫=⟪truncateAt u (n+1),v⟫
    rw [ih,truncateAt,truncateAt,Finset.sum_range_succ,← add_assoc,inner_add_left _ (term n),
      tail_load hn hv,add_zero]

/-- On the actual experimental mesh, either mixed element gives
the required local cubic space for every discrete velocity. -/
theorem corner_test {A : ℝ} {e : Element} {l : Level box A e}
    (hm : l.onMesh (Tile.mesh (by positivity : 0 < 2^k))) (hv : v ∈ l.space.pair.vel) :
    CornerCubic k v := by
  obtain ⟨_,he,hi⟩ := hm
  obtain ⟨j,hj⟩ := Tile.listed (by positivity : 0 < 2^k) (corner k)
  obtain ⟨i,rfl⟩ := (finCongr he).surjective j
  have h : l.triangulation.elem i=(corner k).triangle := (hi i).trans hj
  intro t
  rw [← h]
  exact l.shapes.cubic hv i t

/-- The projection used to initialize either physical scheme is
exactly the one computed from the hat and the first `k` terms. -/
theorem exact_initial_projection {A : ℝ} {e : Element} {l : Level box A e}
    (hm : l.onMesh (Tile.mesh (by positivity : 0 < 2^k))) :
    l.projectTo roughVelocity=l.projectTo (truncateAt hatVelocity k) := by
  apply ext_inner_right ℝ
  intro v
  unfold Level.projectTo
  rw [Spatial.project_test,Spatial.project_test]
  exact exact_load (corner_test hm (l.space.pair.member v)) hatVelocity

end CNSAV.Experiment
