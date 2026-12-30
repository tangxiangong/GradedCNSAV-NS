import CNSAV.LevelAnalysis
import CNSAV.StrongTransfer
import CNSAV.EvolutionBounds
import CNSAV.DualSemigroup
import CNSAV.DiscreteExponential
import CNSAV.StokesGenerator
import CNSAV.HelmholtzPotential
import CNSAV.StokesExtension
import CNSAV.BoundarySpaces

/-! Stationary and homogeneous Stokes estimates on an actual mixed mesh, for both classes of rough inputs. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {a : Heat K (helm Ω)} {t : ℝ}

/-- The unbounded graph and strongly continuous projected evolution
in the common mass space. The stationary force is unrestricted. -/
structure Homogeneous (a : Heat K (helm Ω)) : Prop where
  /-- Identification of the continuous boundary and divergence conditions. -/
  spaces : BoundarySpaces Ω
  /-- The normalized Neumann equation determines the gradient
  part of any mass field, including loads outside the solenoidal space. -/
  helmholtz : ∀ x : Velocity Ω, ∃ p ∈ (pressure Ω).space, x=helm Ω x+gradQ Ω p ∧
    helm Ω (gradQ Ω p)=0 ∧ ∀ q ∈ (pressure Ω).space, (∀ z ∈ scalarFirst Ω false,
      ⟪gradQ Ω q,gradQ Ω z⟫=⟪x,gradQ Ω z⟫) ↔ q=p
  /-- K is the variational inverse extended by zero off the kernel. -/
  stationary : ∀ x, Stokes x (K x)
  /-- Symmetry, positivity and null space. -/
  inverse : Inverse K (helm Ω)
  /-- The physical graph on the solenoidal mass space is self-adjoint. -/
  adjoint : ∀ u ∈ free Ω, ∀ y ∈ free Ω,
    (∀ v ∈ stokesDomain Ω, ⟪u,Domain.stokes Ω v⟫=⟪y,v⟫) ↔
      u ∈ stokesDomain Ω ∧ Domain.stokes Ω u=y
  /-- Strict negativity on nonzero fields in the domain. -/
  negative : ∀ v ∈ stokesDomain Ω, v ≠ 0 → ⟪Domain.stokes Ω v,v⟫ < 0
  /-- Weak Stokes action on the entire energy space. -/
  variational : ∀ v w : Energy.space Ω, Energy.variational Ω v w=
    -⟪grad Ω (Energy.mass Ω v),grad Ω (Energy.mass Ω w)⟫
  /-- Equality with the strong graph for every solenoidal mass representative. -/
  domain : ∀ v : Energy.space Ω, ∀ x ∈ free Ω,
    Energy.pivot (Energy.mass Ω) x=Energy.variational Ω v ↔
      Energy.mass Ω v ∈ stokesDomain Ω ∧ Domain.stokes Ω (Energy.mass Ω v)=x
  /-- Composition with both time-zero endpoints allowed. -/
  compose : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → a.E (s+t)=(a.E t).comp (a.E s)
  /-- The actual strong equation at positive times. -/
  generator : ∀ t : ℝ, 0 < t → ∀ x, a.E t x ∈ stokesDomain Ω ∧
    HasDerivAt (fun s => a.E s x) (Domain.stokes Ω (a.E t x)) t

/-- Construct the common Stokes evolution before choosing a mesh. -/
theorem ClassicalEstimates.homogeneous (d : ClassicalEstimates Ω κ r C)
    (hs : strong Ω ≤ bounded Ω) (sol : ∀ x, Stokes x (K x)) :
    ∃ a : Heat K (helm Ω), Homogeneous a := by
  have hd := trace_density Ω
  have p := (elliptic sol d.poincare d.stokes hd hs d.one).inverse
  obtain ⟨a⟩ := p.heat_exists
  exact ⟨a,boundary_spaces Ω,helmholtz_potential,sol,p,fun _ hu _ hy => d.stokes.adjoint hd hu hy,
    fun _ h => stokes_negative hd d.poincare h,Energy.weak_test,
    fun v _ => Energy.domain_iff d.stokes v,fun _ _ => a.semigroup p,
    fun _ ht => d.stokes.evolution hd sol p a ht⟩

/-- Homogeneous matrix solution operator on the original mesh. -/
noncomputable def Level.heat (l : Level Ω A e) :=
  matrixHeat l.space.identify l.space.mass.subtypeₗᵢ

/-- The three linear bounds used in the spatial comparison, with
the finite-dimensional exponential and the continuous Stokes evolution
acting on the same input. The two lower exponents apply to general
functions with precisely the displayed integrability. -/
structure Level.Linear (l : Level Ω A e) (a : Heat K (helm Ω)) (ε C : ℝ) : Prop where
  /-- Exact homogeneous energies and two strong and operator derivatives
  on the continuous mass evolution, including its value at zero. -/
  continuous : HeatEstimates (fields l.boundedness) (helm Ω) a.E
  /-- The same identities for the actual projected matrix exponential. -/
  discrete : HeatEstimates (fields l.boundedness) (ambient l.space.mass.subtypeₗᵢ) l.heat
  /-- Mass operator difference, including the initial layer. -/
  mass : ∀ t : ℝ, 0 < t → ‖a.E t-l.heat t‖ ≤ min 2 (22*C*l.size^2/t)
  /-- Dual bound at velocity exponent 2/(1+ε). -/
  difference : ∀ t : ℝ, 0 < t → ∀ g : Plane → Plane, MemLp g (index (1+ε)) (area Ω) →
    ∃ z, DualAction (a.E t-l.heat t).toLinearMap g z ∧
      ‖z‖ ≤ Spatial.velocityCost ε C*l.size^(2-2*ε)*t^(ε/2-1)*
        (eLpNorm g (index (1+ε)) (area Ω)).toReal
  /-- Dual bound at tensor exponent 1/(1-ε/2). -/
  divergence : ∀ t : ℝ, 0 < t → ∀ F : Plane → Tensor, MemLp F (index (2-ε)) (area Ω) →
    ∃ z, DualAction (divergenceTest (a.E t)) F z ∧
      ‖z‖ ≤ gradientCost ε C*t^(ε/2-1)*(eLpNorm F (index (2-ε)) (area Ω)).toReal

/-- Mixed stationary estimates imply the three evolving bounds. The
mass estimate uses the two strong Stokes integrals. The same comparison
constant as in the dual estimates works on both element families. -/
theorem Level.Analysis.linear (m : l.Analysis K r)
    (st : StrongBounds Ω ε C) (he : ε ∈ Ioo (0:ℝ) (1/2)) (a : Heat K (helm Ω)) :
    l.Linear a ε (stationaryCost A C) := by
  obtain ⟨hl,hc⟩ := stationaryCost_bounds A C
  have h := stationary_norm m.mesh.elliptic m.mesh.mixed hc
  have p := m.mesh.elliptic.continuous hl
  have q := discrete_conforming l.space.identify l.space.mass.subtypeₗᵢ
    l.scheme.dir l.scheme.grad
  obtain ⟨b⟩ := q.inverse.heat_exists
  have e := spatial_fields (A := A) (st.fields_estimates (trace_density Ω) he)
  refine ⟨p.conforming.heat_estimates a (fun _ _ => rfl),
    q.heat_estimates b (fun _ ht => (b.matrix ht).symm),?_,?_,?_⟩
  · intro t ht
    rw [Level.heat,← b.matrix ht.le]
    exact split_rate a b p.conforming q ht h
  · intro t ht g hg
    rw [Level.heat,← b.matrix ht.le]
    exact dual_difference p q st e he m.mesh.mixed.pos h a b ht hg
  · exact fun _ ht _ hF => dual_divergence p st e he a ht hF

end CNSAV.Domain
