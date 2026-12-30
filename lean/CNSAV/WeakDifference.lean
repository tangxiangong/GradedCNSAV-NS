import CNSAV.WeakTesting
import CNSAV.DualSegment

/-! Energy comparison on every physical time interval for the difference of two weak solutions, using the kinetic energy of just one trajectory. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Metric
variable {T U A C s t r α β : ℝ} {x y u v w z : Velocity Ω}
    {f g : ℝ → Velocity Ω}
namespace Energy
variable {V W : ℝ → space Ω} {D E : ℝ → space Ω →L[ℝ] ℝ}

variable (a : Gagliardo Ω (1/2) C)
    (p : Path (mass Ω) T f V D) (h : Momentum T V D)
    (q : Path (mass Ω) T g W E) (k : Momentum T W E)
include a p h

/-- Every weak trajectory obeys the exact kinetic identity on each
subinterval. No energy inequality is part of the definition. -/
theorem dissipation (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    ‖f t‖^2+2*(∫ r in Ioc s t, ‖V r‖^2)=‖f s‖^2 := by
  have he : (∫ r in Ioc s t, D r (V r))= -(∫ r in Ioc s t, ‖V r‖^2) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) h] with r hr
    exact derivative_work a hr
  have hb := p.segment (mass_injective Ω) hs hst ht
  linarith only [he,hb]

include q k

/-- The energy difference over a segment is controlled by its maximum
times the mass drop of the first solution over the same segment. -/
theorem compare (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {M : ℝ}
    (hm : ∀ r ∈ Icc s t, ‖f r-g r‖^2 ≤ M) :
    ‖f t-g t‖^2-‖f s-g s‖^2 ≤ (C^4/2*‖f s‖^2-C^4/2*‖f t‖^2)*M := by
  have hi := Ioc_subset_Ioc hs ht
  have h₀ := (p.sub q).work.mono_set hi
  have h₁ := p.work.mono_set hi
  have hb : (∫ r in Ioc s t, 2*((D-E) r ((V-W) r))) ≤
      ∫ r in Ioc s t, -(C^4*M)*(D r (V r)) := by
    apply integral_mono_ae (h₀.const_mul _) (h₁.const_mul _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hi h,
      ae_restrict_of_ae_restrict_of_subset hi k,
      ae_restrict_of_ae_restrict_of_subset hi p.represents,
      ae_restrict_of_ae_restrict_of_subset hi q.represents,
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr hr' hf hg hx
    exact derivative_compare a M hr hr' (by rw [hf,hg]; exact hm r (Ioc_subset_Icc_self hx))
  rw [integral_const_mul,integral_const_mul] at hb
  have he := (p.sub q).segment (mass_injective Ω) hs hst ht
  simp only [Pi.sub_apply] at he hb
  have hx := p.segment (mass_injective Ω) hs hst ht
  linarith only [hb,he,congrArg (fun x : ℝ => C^4*M*x) hx]

end Energy

end CNSAV.Domain
