import CNSAV.PhysicalBubble
import CNSAV.SlantedCell

/-! Exact L² mass of the physical velocity packet at every scale and center. -/

namespace CNSAV.Experiment
open FEM Domain Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace Topology ENNReal
variable {i j k m n : ℕ} {x y z : Plane} {r s t a b c : ℝ} {φ ψ : Plane → ℝ}
    {T : Triangle} {Ω : Polygon}
variable {U : Set Plane} {f g : Plane → Plane} {u v : Velocity Ω}

/-- Fixed velocity profile in parameter coordinates after accounting
for the inverse transpose of the parallelogram matrix. -/
noncomputable def profile (x : Plane) : Plane :=
  !₂[(-40*evaluate dxTerms x+200*evaluate dyTerms x)/752,
     -(100*evaluate dxTerms x-30*evaluate dyTerms x)/752]

/-- Evaluation of the physical curl after the affine change of variables. -/
theorem slant_curl (x : Plane) (hs : s ≠ 0) (y : Plane) :
    curlBubble (slant x hs) ((slant x hs).map y)=s⁻¹ • profile y := by
  have h (i : Fin 2) :
      fderiv ℝ ((slant x hs).transport alternating) ((slant x hs).map y) (axis i)=
        s⁻¹*((F.symm (axis i)) 0*evaluate dxTerms y+
          (F.symm (axis i)) 1*evaluate dyTerms y) := by
    rw [Triangle.transport_derivative _ alternating_poly.smooth,slant_inverse,map_smul,
      smul_eq_mul,scalar_direction,(bubble_gradient y).1,(bubble_gradient y).2]
  simp only [curlBubble,clockwise,h,F_inverse]
  ext i
  fin_cases i <;> simp [axis,profile,hs] <;> ring

/-- Smoothness of the pulled-back velocity, also at the sides. -/
theorem profile_continuous : Continuous profile := by
  let T := slant 0 one_ne_zero
  have h : profile=curlBubble T ∘ T.map := by
    funext y
    simp [T,slant_curl]
  rw [h]
  exact (curl_degree T).smooth.continuous.comp T.change.continuous

/-- The quadratic form determined by the slanted metric. -/
theorem profile_square (x : Plane) :
    ‖profile x‖^2=(11600*(evaluate dxTerms x*evaluate dxTerms x)-
      22000*(evaluate dxTerms x*evaluate dyTerms x)+
      40900*(evaluate dyTerms x*evaluate dyTerms x))/752^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp [profile,PiLp.inner_apply,Fin.sum_univ_two]
  ring

/-- The exact coefficient in the experiment, including area change. -/
theorem profile_mass :
    (752:ℝ)/25*(∫ y in interior reference, ‖profile y‖^2)=83/3908520 := by
  have h (p q : List Term) (c : ℝ) :=
    (reference_integrable ((evaluate_continuous p).mul (evaluate_continuous q))).const_mul c
  obtain ⟨h₁,h₂,h₃⟩ := gradient_moments
  simp_rw [profile_square]
  rw [integral_div,integral_add ((h _ _ _).sub' (h _ _ _)) (h _ _ _),
    integral_sub (h _ _ _) (h _ _ _),integral_const_mul,integral_const_mul,integral_const_mul,
    h₁,h₂,h₃]
  norm_num

/-- The true squared norm is independent of both the signed scale
and the location of the patch. -/
theorem bubble_norm (x : Plane) (hs : s ≠ 0)
    (ha : StreamDatum (interior (slant x hs).cell) φ (curlBubble (slant x hs)) v) :
    ‖v‖^2=83/3908520 := by
  rw [ha.square isOpen_interior.measurableSet,Triangle.cell_integral,slant_jac]
  simp_rw [slant_curl,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,integral_const_mul]
  rw [smul_eq_mul,← profile_mass]
  field_simp

end CNSAV.Experiment
