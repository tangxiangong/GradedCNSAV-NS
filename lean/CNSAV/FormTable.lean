import CNSAV.InitialAssembly
import CNSAV.FormQuadrature

/-! A common set of local polynomials for assembly of all mixed matrix entries and right sides. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {U : Set Plane} {f g : Plane → Plane} {u v : Velocity Ω}
variable {A H : ℝ} {mesh : Triangulation Ω n H A}
    {p : Fin n → Plane → Plane} {e : Element}
variable {l : Level Ω A e} {w : Velocity Ω} {P : Scalar Ω} {b : Plane → Plane}
variable {q : Scalar Ω} {r : Rules l.triangulation (formOrder e)}

/-- Quadratic scalar unknowns in the stream formulation. -/
abbrev StreamSpace (l : Level Ω A e) := {q : Scalar Ω // QuadraticStream l.triangulation q}

/-- A vector in the discrete pressure kernel is also a test in
the unreduced mixed velocity space. -/
def trialTest (l : Level Ω A e) (u : l.space.mass) : l.space.pair.vel :=
  ⟨u,l.space.pair.member u⟩

/-- The curl of each trial stream is already in the RT range. -/
theorem fixes_stream (l : Level Ω A e) (q : StreamSpace l) :
    l.flux (rotation Ω (gradQ Ω q))=rotation Ω (gradQ Ω q) := by
  have h := l.rt.best (rotation Ω (gradQ Ω q)) q.prop.rt.1 (helm_fixed.mpr q.prop.rt.2)
  rw [sub_self,norm_zero] at h
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h)).symm

/-- Local polynomial representatives. Their values on open cells
are used for every assembly, including tests outside the kernel. -/
structure FormTable (l : Level Ω A e) where
  /-- Velocity pieces, of degree two or three. -/
  vel : l.space.pair.vel → Fin l.count → Plane → Plane
  /-- Affine pressure pieces. -/
  pres : l.space.pair.pres → Fin l.count → Plane → ℝ
  /-- Affine curls of the quadratic scalar pieces. -/
  curl : StreamSpace l → Fin l.count → Plane → Plane
  /-- Local correctness in the velocity mass space. -/
  velocity : ∀ u : l.space.pair.vel, Values l.triangulation (u : Velocity Ω) (velocityOrder e) (vel u)
  /-- Local correctness in the pressure mass space. -/
  pressure : ∀ (p : l.space.pair.pres) i, FEM.Polynomial 1 (pres p i) ∧
    rep (p : Scalar Ω) =ᵐ[volume.restrict (interior (l.triangulation.elem i).cell)] pres p i
  /-- Local correctness of the projected advectors. -/
  stream : ∀ q : StreamSpace l, Values l.triangulation (rotation Ω (gradQ Ω q)) 1 (curl q)

/-- Representatives can be chosen before any time grid, trial
or test vector. No choice of an L² representative at a quadrature
point is used as a polynomial evaluation. -/
theorem table_exists (l : Level Ω A e) : Nonempty (FormTable l) := by
  choose V hv using fun u : l.space.pair.vel => velocity_values (l := l) u.prop
  choose P hp using fun p : l.space.pair.pres => pressure_values (l := l) p.prop
  have h (q : StreamSpace l) : ∃ B, Values l.triangulation (rotation Ω (gradQ Ω q)) 1 B := by
    have h := flux_values l (rotation Ω (gradQ Ω q))
    rwa [fixes_stream l q] at h
  choose B hb using h
  exact ⟨V,P,B,hv,hp,hb⟩

end CNSAV.Experiment
