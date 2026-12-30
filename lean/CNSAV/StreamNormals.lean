import CNSAV.CommonTrace

/-! Divergence and strong normal trace conditions for the mass-space RT projection. -/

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
namespace Conforming
open Domain.Mixed
variable {l : Level Ω A e} {a₁ : Fin 2}

open Domain.Raviart
variable {Y : Fin n → Plane → Plane} {P : Fin n → Plane → ℝ}
    {o o' : Fin n × Fin 3} {l₁ : Fin 3}

/-- A zero-trace conforming stream has matching normal components
in every orientation. The argument uses equality of the traces on
the closed segment, without a derivative across the interface. -/
theorem stream_normals (hφ : Continuous φ) (hz : ∀ x ∉ Ω.region, φ x=0)
    (hp : ∀ i, FEM.Polynomial 2 (P i)) (he : ∀ i, EqOn φ (P i) (mesh.elem i).cell) :
    NormalTraces mesh (fun i => curlField (P i)) := by
  have hm (o : Fin n × Fin 3) {t} (ht : t ∈ Icc (0:ℝ) 1) :
      φ (param mesh o t)=P o.1 (param mesh o t) :=
    he o.1 ((mesh.elem o.1).point_mem o.2 ht)
  constructor
  · intro o o' ho t ht
    obtain ⟨s,hs,hs'⟩ := other_side ho ht
    unfold observe
    rw [← hs']
    apply common_normal _ _ (hp o'.1) (hp o.1) _ hs
    intro r hr
    have hh : o ∈ incident mesh o' := incident_iff.mpr (incident_iff.mp ho).symm
    obtain ⟨t',ht',he'⟩ := other_side hh hr
    change P o'.1 (param mesh o' r)=P o.1 (param mesh o' r)
    rw [← hm o' hr,← he',hm o ht']
  · intro o ho t ht
    have hh : EqOn (φ ∘ param mesh o) (fun _ => 0) (Ioo (0:ℝ) 1) :=
      fun _ hr => hz _ (ho _ hr)
    have hc := hh.closure (hφ.comp (param_continuous mesh o)) continuous_const
    rw [closure_Ioo zero_lt_one.ne] at hc
    have hs : EqOn (P o.1 ∘ param mesh o) ((fun _ => (0:ℝ)) ∘ param mesh o) (Icc (0:ℝ) 1) :=
      fun r hr => (hm o hr).symm.trans (hc hr)
    have h := common_normal (mesh.elem o.1) o.2 (hp o.1)
      ((FEM.Polynomial.constant 0).mono (by decide)) hs ht
    exact h.trans (by simp [curlField,PiLp.inner_apply,Fin.sum_univ_two])

/-- The solenoidal subspace of RT₁ consists of piecewise affine fields
with zero divergence on each cell and classical normal conditions. -/
def FluxForm (mesh : Triangulation Ω n h A) (v : Velocity Ω) :=
  ∃ Y : Fin n → Plane → Plane, NormalTraces mesh Y ∧ ∀ i,
    PolyField 1 (Y i) ∧ (∀ x, divPoint (Y i) x=0) ∧
      rep v =ᵐ[volume.restrict (interior (mesh.elem i).cell)] Y i

/-- Recover the classical solenoidal RT₁ field with its boundary and
interface values from the weak normal condition in the mass space. -/
theorem flux_form (hp : RTShape mesh (rep v)) (hv : v ∈ free Ω) : FluxForm mesh v := by
  obtain ⟨q,⟨hq,rfl⟩,_⟩ := rt_stream_iff.mp ⟨hp,hv⟩
  obtain ⟨φ,P,hφ,hz,h⟩ := stream_values hq
  refine ⟨fun i => curlField (P i),stream_normals hφ hz (fun i => (h i).1)
    (fun i => (h i).2.1),?_⟩
  intro i
  have hf := curl_poly (h i).1
  have he := curl_rep hq (h i).1 (h i).2.2
  refine ⟨hf,?_,he⟩
  intro x
  have hd := affine_zero_trace hv (mesh.inside i) hf he
  simp only [divPoint,← component_derivative hf.smooth] at hd ⊢
  rwa [affine_derivative (hf 0) x 0,affine_derivative (hf 1) x 0]

end Conforming

end CNSAV.Domain
