import CNSAV.MassSpace

/-! Ordinary Lq norms and subspaces on the polygon. The reciprocal
index t=2/q includes the essential supremum at t=0. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {v w : Mass Ω E} {t : ℝ}

/-- Exponent of the ordinary Lebesgue space at reciprocal index t. -/
noncomputable def index (t : ℝ) : ℝ≥0∞ := 2/ENNReal.ofReal t

/-- Index zero means essential supremum. -/
@[simp] theorem index_zero : index 0=⊤ := by rw [index,ENNReal.ofReal_zero,ENNReal.div_zero (by norm_num)]

/-- Index one means the mass norm. -/
@[simp] theorem index_one : index 1=2 := by simp [index]

/-- All admissible indices give genuine norms. -/
theorem index_ge (ht : t ≤ 1) : 1 ≤ index t := by
  have hh : ENNReal.ofReal t ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal ht
  exact (show (1:ℝ≥0∞) ≤ index 1 by simp).trans (ENNReal.div_le_div_left hh 2)

/-- Complementary indices are exactly Hölder triples for L² output. -/
theorem index_holder (ht : t ∈ Icc (0:ℝ) 1) :
    ENNReal.HolderTriple (index t) (index (1-t)) 2 := by
  rw [ENNReal.holderTriple_iff,index,index,
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num)),
    ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num)),
    ← ENNReal.add_div,← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2),add_sub_cancel]
  simp

/-- The measured Lq norm of a mass vector. Statements with the
quantity as an upper bound also establish finiteness at q. -/
noncomputable def normAt (t : ℝ) (v : Mass Ω E) :=
  (eLpNorm v (index t) (area Ω)).toReal

/-- Nonnegative values of the real norm measurement. -/
theorem normAt_nonneg (t : ℝ) (v : Mass Ω E) : 0 ≤ normAt t v :=
  ENNReal.toReal_nonneg

/-- Identification with the given Hilbert norm. -/
@[simp] theorem normAt_one (v : Mass Ω E) : normAt 1 v=‖v‖ := by
  rw [normAt,index_one,Lp.norm_def]

/-- Finiteness at a given Lebesgue exponent inside the mass space. -/
noncomputable def finiteAt (Ω : Polygon) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) : Submodule ℝ (Mass Ω E) where
  carrier := {v | MemLp (v : Mass Ω E) (index t) (area Ω)}
  zero_mem' := MemLp.zero.ae_eq (Lp.coeFn_zero E 2 (area Ω)).symm
  add_mem' {v w} hv hw :=
    ((show MemLp v _ _ from hv).add hw).ae_eq (Lp.coeFn_add v w).symm
  smul_mem' a v hv :=
    ((show MemLp v _ _ from hv).const_smul a).ae_eq (Lp.coeFn_smul a v).symm

variable [NormedSpace ℝ E]

/-- Characterization of the finite subspace in terms of MemLp. -/
theorem finiteAt_iff : v ∈ finiteAt Ω E t ↔ MemLp v (index t) (area Ω) := Iff.rfl

/-- Mass vectors have finite norm at index one. -/
theorem finite_one (v : Mass Ω E) : v ∈ finiteAt Ω E 1 := by
  rw [finiteAt_iff,index_one]
  exact Lp.memLp _

/-- On a bounded domain the essential supremum controls finiteness
at every other index. -/
theorem finite_of_sup (hv : v ∈ finiteAt Ω E 0) (t : ℝ) : v ∈ finiteAt Ω E t := by
  rw [finiteAt_iff,index_zero] at hv
  exact hv.mono_exponent le_top

/-- Homogeneity of the measured norm. -/
theorem normAt_smul (t : ℝ) (v : Mass Ω E) (a : ℝ) :
    normAt t (a • v)=‖a‖*normAt t v := by
  rw [normAt,normAt,eLpNorm_congr_ae (Lp.coeFn_smul a v),eLpNorm_const_smul,
    ENNReal.toReal_mul]
  simp

/-- Minkowski inequality on the finite subspace. -/
theorem normAt_add (ht : t ≤ 1) (hv : v ∈ finiteAt Ω E t) (hw : w ∈ finiteAt Ω E t) :
    normAt t (v+w) ≤ normAt t v+normAt t w := by
  rw [finiteAt_iff] at hv hw
  simp only [normAt,eLpNorm_congr_ae (Lp.coeFn_add v w)]
  rw [← ENNReal.toReal_add hv.2.ne hw.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hv.2.ne,hw.2.ne⟩)
    (eLpNorm_add_le hv.1 hw.1 (index_ge ht))

/-- The same inequality for a difference, used on element gradients. -/
theorem normAt_sub (ht : t ≤ 1) (hv : v ∈ finiteAt Ω E t) (hw : w ∈ finiteAt Ω E t) :
    normAt t (v-w) ≤ normAt t v+normAt t w := by
  rw [finiteAt_iff] at hv hw
  simp only [normAt,eLpNorm_congr_ae (Lp.coeFn_sub v w)]
  rw [← ENNReal.toReal_add hv.2.ne hw.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hv.2.ne,hw.2.ne⟩)
    (eLpNorm_sub_le hv.1 hw.1 (index_ge ht))

end CNSAV.Domain
