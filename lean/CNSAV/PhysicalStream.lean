import CNSAV.WeakPotential
import CNSAV.RTMoments

/-! Ordinary elliptic inputs for the stream construction on the physical polygon. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {p : Scalar Ω} {A : ℝ} {L U : ClassNorm (Velocity Ω)}
    {hs : strong Ω ≤ bounded Ω}

/-- Physical scalar gradient, rotated gradient, curl and Laplacian,
with separate boundary and mean normalizations of H². -/
noncomputable def operators (Ω : Polygon) : ScalarOps (Velocity Ω) (Scalar Ω) where
  second := scalarSecond Ω
  normalized := second Ω ⊓ meanZero Ω
  boundary := second Ω ⊓ scalarFirst Ω true
  grad := gradQ Ω
  rot := (rotation Ω).comp (gradQ Ω)
  curl := curl Ω
  lap := (divergence Ω).comp (gradQ Ω)

/-- Convex polygon Dirichlet Poisson regularity for the weak
solution of -Δp=f. See Grisvard, Chapter 3, pp. 132–181 (2011). -/
def DirichletPoisson (Ω : Polygon) (A : ℝ) :=
  ∀ f : Scalar Ω, ∃ p ∈ second Ω ⊓ scalarFirst Ω true,
    (∀ w ∈ scalarFirst Ω true, ⟪gradQ Ω p,gradQ Ω w⟫=⟪f,w⟫) ∧ secondNorm p ≤ A*‖f‖

/-- Test the weak Poisson equation with compact scalars to obtain
the signed Laplacian required by the stream construction. -/
theorem DirichletPoisson.laplacian (a : DirichletPoisson Ω A) (q : Scalar Ω) :
    ∃ p ∈ (operators Ω).boundary, (operators Ω).lap p=q ∧
      (operators Ω).second.size p ≤ A*‖q‖ := by
  obtain ⟨p,hp,ht,he⟩ := a (-q)
  rw [norm_neg] at he
  refine ⟨p,hp,?_,he⟩
  apply sub_eq_zero.mp
  apply scalar_separate
  intro φ hφ
  have h := grad_spec (u := gradQ Ω p) hp.1.2
  have hh := ht hφ.mass ⟨_,hφ.scalar_grad true⟩
  rw [real_inner_comm,inner_neg_left,real_inner_comm _ q,component_pair,Fin.sum_univ_two,
    hφ.direction,hφ.direction] at hh
  change ⟪hφ.mass,divergence Ω (gradQ Ω p)-q⟫=0
  rw [inner_sub_right,divergence,LinearMap.comp_apply,trace,LinearMap.add_apply,
    inner_add_right,(h 0 0).parts hφ,(h 1 1).parts hφ]
  linarith only [hh]

/-- Assemble the Helmholtz input solely from ordinary scalar
elliptic facts on the polygon and trace density. -/
theorem stream (hd : TraceDensity Ω) (a : DirichletPoisson Ω A)
    (p : PotentialLemma Ω) (m : MeanPoincare Ω A) (ha : 1 ≤ A)
    (hs : strong Ω ≤ bounded Ω) (L U : ClassNorm (Velocity Ω)) :
    Stream (forms hs) (classes L U) (operators Ω) A := by
  refine ⟨?_,a.laplacian,?_,fun _ hu hc => p.regular m ha hu hc,
    fun _ hq => helm_gradient hq.1.1,fun _ hq _ hv => pressure_parts hd hq.1.1 hv⟩
  · intro v _
    change ‖curl Ω v‖ ≤ 2*firstNorm v
    rw [curl,LinearMap.comp_apply,LinearMap.sub_apply,firstNorm]
    exact (norm_sub_le _ _).trans ((add_le_add (coord_mass _ _) (coord_mass _ _)).trans
      (by linarith only [norm_nonneg v]))
  · intro ψ hψ
    have h : gradQ Ω ψ ∈ first Ω := hψ.1.2
    refine ⟨⟨_,(grad_spec h).turn⟩,?_,curl_rotation h,helm_fixed.mpr (rotated_free hd hψ.2)⟩
    change firstNorm (rotation Ω (gradQ Ω ψ)) ≤ 2*secondNorm ψ
    rw [firstNorm,rotation_mass,rotation_gradient h,rowRotation_mass,secondNorm,firstNorm]
    linarith only [norm_nonneg ψ,norm_nonneg (gradQ Ω ψ),norm_nonneg (grad Ω (gradQ Ω ψ))]

/-- The normalized pressure tests of the RT comparison are exactly
the weak gradient tests in the continuous mass constraint. -/
theorem helmholtzTests (Ω : Polygon) :
    HelmholtzTests (helm Ω) (pressure Ω) (operators Ω) := fun _ => free_pressure

end CNSAV.Domain
