import CNSAV.AssembledScheme

/-! The two experiment loads computed by finite quadrature, on one and the same mesh, for any assembled run. -/

namespace CNSAV.Experiment
open FEM Domain Set Filter Paper Paper.Partition
open scoped RealInnerProductSpace Topology

variable {A β α d p : ℝ} {k m n i : ℕ} {e : Element} {l : Level box A e}

/-- The two fixed initial data used in the numerical experiments. -/
inductive Datum
  /-- The compactly supported product of two hats, differentiated by rotation. -/
  | hat
  /-- The same datum plus the orthogonal series of corner packets. -/
  | critical

namespace Datum

/-- Analytic datum independent of the mesh. -/
noncomputable def velocity : Datum → Velocity box
  | hat => hatVelocity
  | critical => roughVelocity

/-- Membership in the continuous solenoidal mass space. -/
theorem solenoidal (z : Datum) : z.velocity ∈ free box := by
  cases z
  · exact experimental_data.1
  · exact experimental_data.2.1

/-- Quadrature precision for the two initial problems. -/
def order : Datum → ℕ
  | hat => 8
  | critical => 12

/-- The pointwise input to quadrature on the mesh of 2^k subdivisions. -/
noncomputable def value (z : Datum) (k : ℕ) : Plane → Plane :=
  match z with
  | hat => turn hatGradient
  | critical => initialValue k

/-- Polynomial representative of a full velocity test on the input
triangulation. The choices are made independently of the datum. -/
noncomputable def testPieces (h : l.onMesh (dyadic k)) (v : l.space.pair.vel) :=
  (velocity_pieces (tile_shape h v.prop)).choose

/-- Initial load with only finitely many terms and point evaluations. -/
noncomputable def load (z : Datum) (h : l.onMesh (dyadic k)) (r : Rules (dyadic k) z.order)
    (v : l.space.pair.vel) :=
  ∑ i, (r i).apply (fun x => ⟪z.value k x,testPieces h v i x⟫)

/-- Exactness of the finite formula on all mixed velocity tests
against the analytic datum. -/
theorem load_eq (z : Datum) (hk : 3 ≤ k) (h : l.onMesh (dyadic k))
    (r : Rules (dyadic k) z.order) (v : l.space.pair.vel) :
    z.load h r v=⟪z.velocity,(v : Velocity box)⟫ := by
  have hp := (velocity_pieces (tile_shape h v.prop)).choose_spec
  have h₀ := initial_assembly hk h
  cases z
  · exact h₀.hat r _ v.prop _ hp
  · exact (h₀.critical r).2 _ v.prop _ hp

/-- The assembled equations have the same solutions as the
original weighted equations for the fixed datum. -/
theorem assembled (z : Datum) (hk : 3 ≤ k) (h : l.onMesh (dyadic k))
    (r : Rules (dyadic k) z.order) (a : Assembly l) (b : l.Algorithm 1 z.velocity)
    {N j : ℕ} {t : ℕ → ℝ} (ht : PositivePartition N j t)
    {U Y : ℕ → l.space.mass} {S : ℕ → ℝ} :
    a.System N j t 1 (z.load h r) U Y S ↔ WeightedTrajectory N j t 1 (1/1)
      (l.projectTo z.velocity) l.space.identify l.convection U Y S :=
  a.weighted_iff (z.load_eq hk h r) b ht

end Datum

end CNSAV.Experiment
