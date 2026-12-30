import CNSAV.InitialQuadrature
import CNSAV.EndpointAlgorithm

/-! Quadrature loads against the full velocity space of the actual mixed level. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {u v w : Velocity box}
variable {A : ℝ} {e : Element} {l : Level box A e} {hm : 0 < m}
    {F : Plane → Plane} {q : ∀ i, Quadrature ((Tile.mesh hm).elem i) n}
    {P : Scalar box}

/-- A physical velocity test on the input triangulation, before
elimination of the discrete pressure. -/
theorem tile_shape (h : l.onMesh (Tile.mesh hm)) (hv : v ∈ l.space.pair.vel) :
    VelocityShape (Tile.mesh hm) e (rep v) := by
  obtain ⟨_,hn,hi⟩ := h
  have hab := ((l.shapes.velocity _).mp hv).2
  cases e <;> intro j a <;> obtain ⟨i,rfl⟩ := (finCongr hn).surjective j
  · have h := hab i a
    rw [hi] at h
    exact h
  · have h := hab i a
    change ∃ f c, FEM.Polynomial 1 f ∧ (fun x => rep v x a)
        =ᵐ[volume.restrict (interior (l.triangulation.elem i).cell)]
        (fun x => f x+c*(l.triangulation.elem i).bubble x) at h
    rw [hi] at h
    exact h

/-- An initial quadrature rule is exact if its load agrees with
the untruncated L² datum on the entire mixed test space. -/
def ExactLoad (l : Level box A e) (q : ∀ i, Quadrature ((Tile.mesh hm).elem i) n)
    (F : Plane → Plane) (u : Velocity box) :=
  ∀ v ∈ l.space.pair.vel, ∀ p, Pieces (Tile.mesh hm) v 3 p →
    (∑ i, (q i).apply (fun z => ⟪F z,p i z⟫))=⟪u,v⟫

/-- The initial mixed equation with an assembled right side. The
velocity unknown belongs to the pressure kernel by construction. -/
def InitialSystem (l : Level box A e) (q : ∀ i, Quadrature ((Tile.mesh hm).elem i) n)
    (F : Plane → Plane) (U : l.space.mass) (P : Scalar box) :=
  P ∈ l.space.pair.pres ∧ ∀ v ∈ l.space.pair.vel, ∀ p, Pieces (Tile.mesh hm) v 3 p →
    ⟪(U : Velocity box),v⟫-(∑ i, (q i).apply (fun z => ⟪F z,p i z⟫))=⟪P,divergence box v⟫

/-- Exact assembly is equivalent to the full physical mass
projection equation, including its pressure multiplier. -/
theorem ExactLoad.iff_balance (h : ExactLoad l q F u) (he : l.onMesh (Tile.mesh hm))
    (U : l.space.mass) (P : Scalar box) :
    InitialSystem l q F U P ↔ l.space.pair.Balance 0 U 0 (-u) P := by
  constructor
  · rintro ⟨hp,hb⟩
    refine ⟨hp,?_⟩
    intro v hv
    obtain ⟨p,hh⟩ := velocity_pieces (tile_shape he hv)
    have hx := hb v hv p hh
    rw [h v hv p hh] at hx
    rw [zero_mul,add_zero,inner_neg_left,← sub_eq_add_neg]
    exact hx
  · rintro ⟨hp,hb⟩
    refine ⟨hp,?_⟩
    intro v hv p hh
    rw [h v hv p hh]
    have hx := hb v hv
    rw [zero_mul,add_zero,inner_neg_left,← sub_eq_add_neg] at hx
    exact hx

/-- Solving the assembled initial system returns precisely the
prescribed projection of the full datum. The multiplier is unique. -/
theorem ExactLoad.solve (h : ExactLoad l q F u) (he : l.onMesh (Tile.mesh hm))
    (st : Stable l.space.pair A) (U : l.space.mass) :
    (∃! P, InitialSystem l q F U P) ↔ U=l.projectTo u := by
  simp_rw [h.iff_balance he]
  rw [Pair.balance_iff st]
  simp [Level.projectTo,← sub_eq_add_neg,sub_eq_zero]

/-- Every solution of the mixed quadrature system has the same
velocity. The inf-sup condition is only needed to fix the pressure. -/
theorem ExactLoad.identify (h : ExactLoad l q F u) (he : l.onMesh (Tile.mesh hm))
    {U : l.space.mass} (hz : InitialSystem l q F U P) : U=l.projectTo u := by
  have hmixed := ((h.iff_balance he U P).mp hz).projected
  simpa [Level.projectTo,← sub_eq_add_neg,sub_eq_zero] using hmixed

end CNSAV.Experiment
