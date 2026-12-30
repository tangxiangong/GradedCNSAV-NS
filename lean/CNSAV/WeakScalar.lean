import CNSAV.MassSpace
import CNSAV.PartialDerivative

/-! Distributional partial derivatives of concrete mass fields.
Zero trace is encoded by testing their zero extensions on the
whole plane. Uniqueness uses the fundamental lemma in mathlib. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
variable {u v w x : Scalar Ω} {i j : Fin 2} {b : Bool}

/-- A linear single-valued relation on a vector space. Its domain
need not be closed in the mass topology. -/
structure Graph {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (P : E → F → Prop) : Prop where
  /-- Zero pair. -/
  zero : P 0 0
  /-- Closure under linear combinations. -/
  combine : ∀ x y a b, P x a → P y b → ∀ c : ℝ, P (x+c • y) (a+c • b)
  /-- Uniqueness of the second component. -/
  unique : ∀ x a b, P x a → P x b → a=b

section Graph
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {P : E → F → Prop} (g : Graph P)

/-- Natural algebraic domain of the graph. -/
def Graph.domain (g : Graph P) : Submodule ℝ E :=
  linearClass (fun x => ∃ y, P x y) ⟨_,g.zero⟩ (by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩ c
    exact ⟨_,g.combine _ _ _ _ ha hb c⟩)

include g
/-- There is a total linear representative which agrees with the
graph at each point of its domain. Its other values are never used. -/
theorem Graph.extension : ∃ f : E →ₗ[ℝ] F, ∀ x y, P x y → f x=y := by
  have h (x : g.domain) : ∃ y, P x y := x.prop
  choose v hv using h
  let L : g.domain →ₗ[ℝ] F :=
    { toFun := v
      map_add' := fun x y => g.unique _ _ _ (hv _) (by
        simpa using g.combine _ _ _ _ (hv x) (hv y) 1)
      map_smul' := fun c x => g.unique _ _ _ (hv _) (by
        simpa using g.combine _ _ _ _ g.zero (hv x) c) }
  obtain ⟨f,hf⟩ := L.exists_extend
  refine ⟨f,fun x y hp => ?_⟩
  let z : g.domain := ⟨x,y,hp⟩
  exact (LinearMap.congr_fun hf z).trans (g.unique x (v z) y (hv z) hp)

/-- Algebraic realization of the graph as a linear map. -/
noncomputable def Graph.map (g : Graph P) := g.extension.choose

/-- A known graph pair determines the value of the linear realization. -/
theorem Graph.eval {x : E} {y : F} (h : P x y) : g.map x=y :=
  g.extension.choose_spec _ _ h

/-- The total map satisfies the graph relation on its natural domain. -/
theorem Graph.spec {x : E} (h : x ∈ g.domain) : P x (g.map x) := by
  obtain ⟨y,hy⟩ := h
  rwa [g.eval hy]

end Graph

/-- The test region is either the domain itself or the entire plane
when imposing the homogeneous Dirichlet condition. -/
def testing (Ω : Polygon) (b : Bool) : Set Plane := if b then univ else Ω.region

/-- Distributional partial derivative of two scalar L² classes. -/
def Diff (b : Bool) (j : Fin 2) (v w : Scalar Ω) :=
  Partial (testing Ω b) (axis j) (rep v) (rep w)

/-- The zero-trace derivative is also the interior derivative. -/
theorem Diff.interior (h : Diff true j v w) : Diff false j v w :=
  fun φ ht => h φ ⟨ht.1,ht.2.1,by simp [testing]⟩

private theorem integral_combo (v w : Scalar Ω) (c : ℝ) {φ : Plane → ℝ}
    (h : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ z, φ z*rep (v+c • w) z)=(∫ z, φ z*rep v z)+c*(∫ z, φ z*rep w z) := by
  have hi (z : Scalar Ω) : Integrable (fun a => φ a*rep z a) :=
    (rep_integrable z).locallyIntegrable.integrable_smul_left_of_hasCompactSupport h hc
  rw [← integral_const_mul,← integral_add (hi _) ((hi _).const_mul _)]
  apply integral_congr_ae
  filter_upwards [rep_add v (c • w),rep_smul c w] with z hz he
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hz he
  rw [hz,he]
  ring

/-- Linearity of weak derivatives on both test domains. -/
theorem Diff.combine (hv : Diff b j v w) (hu : Diff b j u x) (c : ℝ) :
    Diff b j (v+c • u) (w+c • x) := by
  intro φ hφ
  have hd : Continuous (fun z => fderiv ℝ φ z (axis j)) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_combo _ _ _ hφ.1.continuous hφ.2.1,
    integral_combo _ _ _ hd (hφ.2.1.fderiv_apply ℝ (axis j)),hv _ hφ,hu _ hφ]
  ring

/-- A scalar distributional derivative, when it exists in L²,
is unique as an equivalence class on the polygon. -/
theorem Diff.unique (hv : Diff b j v w) (hu : Diff b j v u) : w=u := by
  have he : Ω.region ⊆ testing Ω b := by cases b <;> simp [testing]
  have hi := (rep_integrable w).sub (rep_integrable u)
  have hz := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hi.locallyIntegrable.locallyIntegrableOn Ω.region) (by
      intro φ hφ hc ht
      have ht' : TestOn (testing Ω b) φ := ⟨hφ,hc,ht.trans he⟩
      have hw := (rep_integrable w).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        hφ.continuous hc
      have hx := (rep_integrable u).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
        hφ.continuous hc
      simp only [Pi.sub_apply,smul_eq_mul,mul_sub] at hw hx ⊢
      rw [integral_sub hw hx,hv _ ht',hu _ ht',sub_self])
  exact rep_ext ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr
    (hz.mono fun _ h hx => sub_eq_zero.mp (h hx)))

/-- The natural linear graph of each partial derivative. -/
theorem scalarGraph (Ω : Polygon) (b : Bool) (j : Fin 2) :
    Graph (Diff (Ω := Ω) b j) := by
  refine ⟨?_,fun _ _ _ _ h₁ h₂ c => Diff.combine h₁ h₂ c,
    fun _ _ _ h₁ h₂ => Diff.unique h₁ h₂⟩
  intro φ _
  have hz (g : Plane → ℝ) : (∫ z, g z*rep (0 : Scalar Ω) z)=0 := by
    rw [← integral_zero Plane ℝ]
    exact integral_congr_ae ((rep_zero (Ω := Ω) (E := ℝ)).mono (fun z he => (congrArg (g z * ·) he).trans (mul_zero _)))
  rw [hz,hz,neg_zero]

end CNSAV.Domain
