import CNSAV.SpatialChoice

/-! Assembly of the integral comparison and absorption time from the continuous and semidiscrete equations. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
variable {a : Heat K (helm Ω)} {t s : ℝ} {f : ℝ → Velocity Ω} {w : MixedPath l x}
    {hs : strong Ω ≤ bounded Ω}

/-- Construct all steps of the physical comparison, with no nonlinear
integral, small-weight or error estimate among the inputs. -/
theorem ClassicalEstimates.comparison (lit : ClassicalEstimates Ω κ r C)
    (b : FamilyBounds B κ β C M A) (hr : r ∈ Ioo (0:ℝ) (1/2))
    (ex : Exact (fields hs) K (helm Ω) x T R f) (hR : 0 < R)
    (he : ε ∈ Ioo (0:ℝ) (1/2)) {Cε : ℝ} (st : StrongBounds Ω ε Cε)
    (m : l.Analysis K r) (a : Heat K (helm Ω)) :
    l.Comparison a x f T ε (spatialChoice ex st he hR A r B.b) := by
  let J := stationaryCost A Cε
  let L := meshCost r A B.b
  let U := pairBound J L ‖x‖ R
  let δ := supTolerance ε J U
  have hu : 0 < U := pairBound_pos _ _ _ _
  have hδ : 0 < δ := (supTolerance_spec he.1 hu J).1
  have hd := trace_density Ω
  have e : FieldEstimates (fields l.boundedness) (helm Ω) ε J :=
    spatial_fields (st.fields_estimates hd he)
  have hl := (stationaryCost_bounds A Cε).1
  have p := m.mesh.elliptic.continuous hl
  have poly := lit.polygon b hr l.boundedness
  have sp := (m.mesh.fractional poly l.scheme m.pressure).toVelocityEstimates
  have gr := green l.boundedness hd (lit.one.trans b.lower)
  have app := m.mesh.approximable poly l.scheme m.pressure m.tests gr ex.datum
  have hε : ε ∈ Ioo (0:ℝ) 1 := ⟨he.1,by linarith [he.2]⟩
  have hm (w : MixedPath l x) : w.Separate f U T :=
    fun _ h => ex.pairAt e p l.scheme.toRealization sp w.flow h
  have hlin := m.linear st he a
  have hint (w : MixedPath l x) (t) (ht : t ∈ Ioc 0 T) : w.Duhamel a f t :=
    w.duhamel a ex p e he ht
  have hc := ex.smallTime_spec e hR hδ
  have hx : ‖x‖ ≤ U := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨m.mesh.mixed.pos,lt_min hc.1 (initialTime_pos sp.one hδ (‖x‖^2) _),
    hlin,hm,?_,?_,hint,?_⟩
  · intro s h
    obtain ⟨w⟩ := l.mixed_path x
    exact l.flux_consistency (hm w s h) hε m.mesh.mixed.pos h.1
      (zero_le_one.trans e.one) (m.mesh.rt_second Cε)
  · intro w s h
    have q := hm w s h
    have h₁ := q.coefficient_le l.scheme.flux e hε.1 hε.2 h.1
    refine ⟨h₁.1,h₁.2.trans (comparison_bounds ε J U).1.2,?_⟩
    intro hsb
    obtain ⟨hs₁,hs₂⟩ := le_min_iff.mp hsb
    have hh := semidiscrete_small sp (projected_budget l.space.mass.subtypeₗᵢ x)
      app w.flow hδ h.1 hs₂
    have h₂ := (mul_le_mul_of_nonneg_left (l.scheme.sup (w.velocity s))
      (Real.sqrt_nonneg s)).trans hh.1
    exact (coefficient_bound e l.scheme.flux hε.1 hε.2 h.1 q.reg q.first q.second
      (hc.2 s h hs₁) h₂).2.trans_eq (supTolerance_spec he.1 hu J).2
  · intro w t ht
    rw [Volterra,show 2*(ε/2)-1=ε-1 by ring]
    exact w.volterra (hm w) (hint w t ht) hlin p e m.mesh.mixed.pos
      (m.mesh.rt_second Cε) hε ht ex.motion.cont hx

end CNSAV.Domain
