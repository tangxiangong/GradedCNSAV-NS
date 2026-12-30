import CNSAV.TensorProductBound
import CNSAV.SkewAdvection

/-! The two unprojected convective loads at the exponents paired with the Stokes estimates. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w : Velocity Ω} {q : Scalar Ω} {g : MatrixField Ω}
    {i j : Fin 2} {b : Bool}
variable {r s ε t : ℝ} {D K : Velocity Ω →L[ℝ] Velocity Ω}
    {hs : strong Ω ≤ bounded Ω}

/-- The discrete force is a genuine member of the dual velocity
space, with one factor in the mass norm and one in L^(2/ε). -/
theorem force_norm (he : 0 ≤ ε) (hu : u ∈ bounded Ω) (v : Velocity Ω) :
    MemLp (advect Ω u v) (index (1+ε)) (area Ω) ∧
    normAt (1+ε) (advect Ω u v) ≤ normAt ε u*‖grad Ω v‖ := by
  have hc : Continuous (Function.uncurry multiply) :=
    (action.continuous.comp continuous_fst).clm_apply continuous_snd
  have h := product_norm he zero_le_one (finite_of_sup hu ε) (finite_one (grad Ω v))
    multiply hc multiply_bound
  rw [add_comm ε,normAt_one] at h
  rw [normAt,eLpNorm_congr_ae (advect_ae hu v)]
  exact ⟨h.1.ae_eq (advect_ae hu v).symm,h.2⟩

/-- Difference of the continuous and discrete transport tensors. -/
noncomputable def stress (D : Velocity Ω →L[ℝ] Velocity Ω) (u v : Velocity Ω) (a : Plane) :=
  outer (u a) (u a)-outer (v a) (D v a)

/-- The three terms of the stress difference, retaining the two error
terms and the independent RT consistency term. -/
theorem stress_split (D : Velocity Ω →L[ℝ] Velocity Ω) (u v : Velocity Ω) :
    stress D u v =ᵐ[area Ω] (fun a => outer ((u-v) a) (D v a)+
      outer (u a) (D (u-v) a)+outer (u a) ((u-D u) a)) := by
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub u v,Lp.coeFn_sub (D u) (D v),Lp.coeFn_sub u (D u)]
    with z ha hb hc
  rw [ha,hb,hc]
  ext i
  simp [stress,outer]
  ring

private theorem index_two (hr : r ≤ 2) : 1 ≤ index r := by
  have h := ENNReal.ofReal_le_ofReal hr
  apply le_trans _ (ENNReal.div_le_div_left h 2)
  norm_num
  exact (ENNReal.div_self (by norm_num) (by norm_num)).symm.le

/-- Hölder estimate for the actual stress tensor in the conjugate of
L^(2/ε). The difference of advectors uses contraction alone. -/
theorem stress_bound (d : Flux (fields hs) (helm Ω) D) (he : ε ∈ Icc (0:ℝ) 1)
    (hu : u ∈ bounded Ω) (v : Velocity Ω) :
    MemLp (stress D u v) (index (2-ε)) (area Ω) ∧
    (eLpNorm (stress D u v) (index (2-ε)) (area Ω)).toReal ≤
      (normAt (1-ε) u+normAt (1-ε) (D v))*(‖u-v‖+‖u-D u‖) := by
  have hz := sub_nonneg.mpr he.2
  have hv : D v ∈ bounded Ω := d.bounded v
  have ha := product_norm zero_le_one hz (finite_one (u-v)) (finite_of_sup hv _)
    outer outer_continuous (fun x y => (outer_norm x y).le)
  have hb := product_norm hz zero_le_one (finite_of_sup hu _) (finite_one (u-D v))
    outer outer_continuous (fun x y => (outer_norm x y).le)
  rw [show 1+(1-ε)=2-ε by ring,normAt_one] at ha
  rw [show 1-ε+1=2-ε by ring,normAt_one] at hb
  have hh : stress D u v =ᵐ[area Ω] (fun a =>
      outer ((u-v) a) (D v a)+outer (u a) ((u-D v) a)) := by
    filter_upwards [Lp.coeFn_sub u v,Lp.coeFn_sub u (D v)] with z hx hy
    rw [hx,hy]
    ext i
    simp [stress,outer]
    ring
  refine ⟨(ha.1.add hb.1).ae_eq hh.symm,?_⟩
  rw [eLpNorm_congr_ae hh]
  have hn := ENNReal.add_ne_top.mpr ⟨ha.1.2.ne,hb.1.2.ne⟩
  apply (ENNReal.toReal_mono hn (eLpNorm_add_le ha.1.1 hb.1.1
    (index_two (sub_le_self _ he.1)))).trans
  rw [ENNReal.toReal_add ha.1.2.ne hb.1.2.ne]
  apply (add_le_add ha.2 hb.2).trans
  linarith only [mul_le_mul_of_nonneg_left (d.error u v) (normAt_nonneg (1-ε) u),
    mul_nonneg (normAt_nonneg (1-ε) (D v)) (norm_nonneg (u-D u))]

end CNSAV.Domain
