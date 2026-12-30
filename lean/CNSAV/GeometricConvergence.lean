import CNSAV.MinimumCells
import CNSAV.PhysicalTriangulation
import CNSAV.Convergence

/-! The physical convergence theorem from the usual inball and quasi-uniformity assumptions. Mixed stability and the affine shape constant are internal. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
open Metric

/-- Convergence from geometric input data alone on a mesh. All
constants precede the cell count, the diameter, every ordered list
of triangles and every time grid. The numerical windows also precede the mesh. The purely spatial threshold only
ensures the presence of three cells for Taylor–Hood. It disappears
for MINI and whenever there are already at least three triangles. -/
theorem geometric_convergence (lit : Literature Ω) (hk : 1 ≤ κ)
    (hx : x ∈ free Ω) (hd : 0 < d) (hdT : d < T)
    (lo : (3:ℝ)/4 < α) (hi : α < 1) (G : ℝ) :
    ∃ (β ρ : ℝ) (f : ℝ → Velocity Ω) (A : ℝ) (c : TimeChoice)
      (D : Ioo (0:ℝ) (1/2) → SpatialChoice) (L : ℝ) (b₀ : ℝ → ℝ)
      (K : Velocity Ω →L[ℝ] Velocity Ω) (path : Heat K (helm Ω))
      (σ : Ioo (0:ℝ) (1/2) → ℝ) (b₁ : ℝ) (q : PrefixBounds d),
      0 < β ∧ 0 < ρ ∧ Homogeneous path ∧ PhysicalSolution x T f ∧
      (∀ f', Solution x T f' → EqOn f f' (Icc 0 T)) ∧
      ∀ (e : Element) (n : ℕ) (h : ℝ) (elem : Fin n → Triangle),
        (⋃ i, (elem i).cell)=closure Ω.region →
        Pairwise (fun i j => Disjoint (interior (elem i).cell) (interior (elem j).cell)) →
        (∀ i j, i ≠ j → (elem i).cell ∩ (elem j).cell=
          convexHull ℝ ((elem i).map '' vertices ∩ (elem j).map '' vertices)) →
        (∀ i, diam (elem i).cell ≤ h) → (∃ i, diam (elem i).cell=h) →
        (∀ i, (elem i).Regular h κ) → (e=.mini ∨ 3 ≤ n ∨ h < ρ) →
        ∃ mesh : Triangulation Ω n h (affineBound κ), mesh.elem=elem ∧ InfSup mesh e β ∧
          (∀ i, (mesh.elem i).Regular h (8*affineBound κ)) ∧
          ∃ l : Level Ω A e, l.onMesh mesh ∧ l.Convergence x f T α G d c D L b₀ path σ b₁ q := by
  have ha : 1 ≤ affineBound κ := (by norm_num : (1:ℝ) ≤ 2).trans (affineBound_two κ)
  obtain ⟨β,ρ,hb,hr,stable⟩ := Mixed.fine_meshes Ω ha
  obtain ⟨f,A,c,D,L,b₀,K,path,σ,b₁,q,hp,hf,hu,all⟩ :=
    convergence lit ha hb hx hd hdT lo hi G
  refine ⟨β,ρ,f,A,c,D,L,b₀,K,path,σ,b₁,q,hb,hr,hp,hf,hu,?_⟩
  intro e n h elem cover disjoint conforming diameter largest regular admissible
  obtain ⟨m,hm⟩ := Triangulation.of_regular hk elem cover disjoint conforming diameter largest regular
  have inf := stable e n h m admissible
  exact ⟨m,hm,inf,m.regular,all e n h m inf⟩

end CNSAV.Domain
