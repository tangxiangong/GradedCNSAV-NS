import CNSAV.CellQuadrature
import CNSAV.CellAssembly

/-! Assembly of exact mass and load integrals from pointwise cell representatives. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {U : Set Plane} {f g : Plane → Plane} {u v : Velocity Ω}
variable {A H : ℝ} {mesh : Triangulation Ω n H A}
    {p : Fin n → Plane → Plane} {e : Element}

/-- Polynomial pieces representing the velocity equivalence class.
The representatives themselves are pointwise fields on every triangle. -/
def Pieces (mesh : Triangulation Ω n H A) (v : Velocity Ω) (k : ℕ)
    (p : Fin n → Plane → Plane) :=
  ∀ i, OpenVector (mesh.elem i) k (p i) ∧
    rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] p i

/-- Each member of either finite element space admits cubic pieces
with the prescribed actual mass values. -/
theorem velocity_pieces (hv : VelocityShape mesh e (rep v)) :
    ∃ p, Pieces mesh v 3 p := by
  choose p hp he using (Cellwise.represent hv.cubic)
  exact ⟨p,fun i => ⟨fun j => (hp i j).openPoly _,he i⟩⟩

/-- A degree bound on a single representative over the entire mesh
gives one particular family of pieces. -/
theorem field_pieces (hf : rep u =ᵐ[area Ω] f)
    (hp : ∀ i, OpenVector (mesh.elem i) k f) :
    Pieces mesh u k (fun _ => f) :=
  fun i => ⟨hp i,ae_restrict_of_ae_restrict_of_subset (mesh.inside i) hf⟩

/-- A quadrature assembly criterion valid for scalars, vector
velocities and matrix gradients alike. -/
theorem assemble_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : Mass Ω E} {p f : Fin n → Plane → E} {d : ℕ}
    (q : ∀ i, Quadrature (mesh.elem i) d)
    (hp : ∀ i, rep u =ᵐ[volume.restrict (interior (mesh.elem i).cell)] p i)
    (hf : ∀ i, rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] f i)
    (hd : ∀ i, OpenPoly (mesh.elem i) d (fun z => ⟪p i z,f i z⟫)) :
    (∑ i, (q i).apply (fun z => ⟪p i z,f i z⟫))=⟪u,v⟫ := by
  have hi : IntegrableOn (fun z => ⟪u z,v z⟫) Ω.region :=
    L2.integrable_inner (𝕜 := ℝ) _ _
  rw [L2.inner_def]
  change _=(∫ z in Ω.region, ⟪u z,v z⟫)
  rw [setIntegral_congr_set (open_cells mesh).symm,
    integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet) mesh.disjoint
      (fun i => hi.mono_set (mesh.inside i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [(q i).integrate (hd i) (le_refl _)]
  apply integral_congr_ae
  filter_upwards [(hp i).symm.trans (cell_rep mesh u i),
    (hf i).symm.trans (cell_rep mesh v i)] with z h₁ h₂
  rw [h₁,h₂]

/-- Exact loads assembled with interior rules of sufficient degree. -/
theorem load_integral {p' : Fin n → Plane → Plane} {d : ℕ}
    (q : ∀ i, Quadrature (mesh.elem i) d)
    (hf : Pieces mesh u k p) (hg : Pieces mesh v j p') (hd : k+j ≤ d) :
    (∑ i, (q i).apply (fun z => ⟪p i z,p' i z⟫))=⟪u,v⟫ :=
  assemble_inner q (fun i => (hf i).2) (fun i => (hg i).2)
    (fun i => ((hf i).1.inner (hg i).1).mono hd)

/-- Exact squared norm by the same element rules. -/
theorem square_integral {d : ℕ} (q : ∀ i, Quadrature (mesh.elem i) d)
    (hf : Pieces mesh u k p) (hd : k+k ≤ d) :
    (∑ i, (q i).apply (fun z => ‖p i z‖^2))=‖u‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using load_integral q hf hf hd

end CNSAV.Experiment
