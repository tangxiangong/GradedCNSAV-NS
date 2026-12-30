import CNSAV.Bessel

/-! Passage from smooth inputs to H^(1+r) × H^r by approximation.
Mass convergence identifies the product. Closed balls recover the
stronger bound without assuming convergence at the target order. -/

namespace CNSAV.FEM
open Set Filter Scale Spatial
open scoped Topology

variable {R W M : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {Ω : Polygon} {B : Radii Ω} {d A r : ℝ} {X : Fields W} {P : W →L[ℝ] W}
variable {D : PlaneMaps R W M} {Z : Submodule ℝ W}
variable {T U : ClassNorm R} {S : Sobolev W}
variable {N : Bessel R} {x y v : R} (p : PlaneNorms D N T U r A)
    (hr : r ∈ Ioo (0:ℝ) (1/2))

/-- A norm bound for a sequence passes to its mass limit when
the balls are closed in mass. The upper bounds may vary. -/
theorem ClosedBalls.limit (cl : ClosedBalls T) {f : ℕ → R} {b : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 c))
    (hs : ∀ n, f n ∈ T.space ∧ T.size (f n) ≤ b n) :
    x ∈ T.space ∧ T.size x ≤ c := by
  have h : ∀ d, c < d → x ∈ T.space ∧ T.size x ≤ d := by
    intro d hd
    apply (cl d).mem_of_tendsto hf
    filter_upwards [hb.eventually (gt_mem_nhds hd)] with n hn
    exact ⟨(hs n).1,(hs n).2.trans hn.le⟩
  refine ⟨(h (c+1) (by linarith)).1,?_⟩
  by_contra! hh
  obtain ⟨d,hd,he⟩ := exists_between hh
  exact he.not_ge (h d hd).2

/-- Bound the norm along the approximating sequence by a majorant
converging to the original norm. -/
theorem ClassNorm.plus_error {f x : R} (hf : f ∈ T.space) (hx : x ∈ T.space) :
    T.size f ≤ T.size x+T.size (f-x) := by
  simpa using T.add _ hx _ (T.space.sub_mem hf hx)

include p

/-- L² convergence of the products. The two terms use, respectively,
supremum convergence and uniform boundedness of the first factor. -/
theorem PlaneNorms.product_limit (hx : x ∈ U.space) (hy : y ∈ T.space)
    {f g : ℕ → R} (hf : ∀ n, f n ∈ D.smooth) (hg : ∀ n, g n ∈ D.smooth)
    (h₁ : Tendsto (fun n => U.size (f n-x)) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => T.size (g n-y)) atTop (𝓝 0)) (j : Fin 2) :
    Tendsto (fun n => N.mul j (f n) (g n)) atTop (𝓝 (N.mul j x y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun n => 2*A*U.size (f n-x)*(T.size y+T.size (g n-y))+
      N.lp 0 x*T.size (g n-y)) atTop (𝓝 0) := by
    simpa using (((h₁.const_mul (2*A)).mul (h₂.const_add (T.size y))).add
      (h₂.const_mul (N.lp 0 x)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) (fun n => ?_)
  have h₃ := U.space.sub_mem (p.smoothHigh (hf n)) hx
  have h₄ := p.smoothLow (hg n)
  have h₅ := T.space.sub_mem h₄ hy
  have he := norm_sub_le_norm_sub_add_norm_sub (N.mul j (f n) (g n)) (N.mul j x (g n))
    (N.mul j x y)
  rw [← LinearMap.sub_apply,← map_sub,← map_sub] at he
  apply he.trans
  apply add_le_add
  · exact (p.holder _ h₃ _ h₄ j).trans (mul_le_mul (p.sup h₃)
      ((p.mass _ h₄).trans (ClassNorm.plus_error h₄ hy)) (norm_nonneg _)
      ((N.nonneg _ _).trans (p.sup h₃)))
  · exact (p.holder _ hx _ h₅ j).trans
      (mul_le_mul_of_nonneg_left (p.mass _ h₅) (N.nonneg _ _))

include hr

/-- The inhomogeneous Leibniz inequality on the actual rough fields.
The limit of the Fourier potentials occurs on the right, with neither
of the two critical finite factors replaced by a larger Sobolev norm. -/
theorem PlaneNorms.sharp_product (go : SmoothLeibniz N D.smooth r A)
    (low : Core T D.smooth) (high : Core U D.smooth) (cl : ClosedBalls T)
    (hx : x ∈ U.space) (hy : y ∈ T.space)
    (hw : ∀ z ∈ D.smooth, |N.potential r z-N.lp r v| ≤ A*D.first.size (z-x)) (j : Fin 2) :
    N.mul j x y ∈ T.space ∧ T.size (N.mul j x y) ≤
      A^3*(N.lp 0 x*T.size y+N.lp r v*N.lp (1-r) y) := by
  obtain ⟨f,hf,h₁⟩ := high x hx
  obtain ⟨g,hg,h₂⟩ := low y hy
  let b n := T.size y+T.size (g n-y)
  let c n := N.lp 0 x+2*A*U.size (f n-x)
  let a n := N.lp r v+A*U.size (f n-x)
  let e n := N.lp (1-r) y+A*T.size (g n-y)
  have hb : Tendsto b atTop (𝓝 (T.size y)) := by simpa [b] using h₂.const_add (T.size y)
  have hc : Tendsto c atTop (𝓝 (N.lp 0 x)) := by
    simpa [c] using (h₁.const_mul (2*A)).const_add (N.lp 0 x)
  have ha : Tendsto a atTop (𝓝 (N.lp r v)) := by
    simpa [a] using (h₁.const_mul A).const_add (N.lp r v)
  have he : Tendsto e atTop (𝓝 (N.lp (1-r) y)) := by
    simpa [e] using (h₂.const_mul A).const_add (N.lp (1-r) y)
  refine cl.limit (p.product_limit hx hy hf hg h₁ h₂ j)
    (((hc.mul hb).add (ha.mul he)).const_mul (A^3)) ?_
  intro n
  refine ⟨p.smoothLow (p.product _ (hf n) _ (hg n) _),
    (p.smooth_estimate hr go (hf n) (hg n) j).trans ?_⟩
  have hd := U.space.sub_mem (p.smoothHigh (hf n)) hx
  have h₃ : N.lp 0 (f n) ≤ c n := by
    have h := p.triangle _ hx _ hd
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add le_rfl (p.sup hd))
  have h₀ := zero_le_one.trans p.one
  have h₄ : N.potential r (f n) ≤ a n := by
    have h := (abs_le.mp (hw _ (hf n))).2
    exact (sub_le_iff_le_add'.mp h).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (p.chain _ hd).2.2 h₀))
  have h₅ : T.size (g n) ≤ b n := ClassNorm.plus_error (p.smoothLow (hg n)) hy
  have h₆ : N.lp (1-r) (g n) ≤ e n := p.factors.low _ hy _ (p.smoothLow (hg n))
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul h₃ h₅ (T.nonneg _) ((N.nonneg _ _).trans h₃))
    (mul_le_mul h₄ h₆ (N.nonneg _ _) ((N.pos _ _).trans h₄))) (by positivity)

/-- Apply both embeddings after passing to the rough Leibniz
inequality. Only the first-order norm and the essential supremum of
the first factor occur in the coefficient. -/
theorem PlaneNorms.multiply (go : SmoothLeibniz N D.smooth r A)
    (low : Core T D.smooth) (high : Core U D.smooth) (cl : ClosedBalls T)
    (hx : x ∈ U.space) (hy : y ∈ T.space) (j : Fin 2) :
    N.mul j x y ∈ T.space ∧ T.size (N.mul j x y) ≤
      A^3*(N.lp 0 x*T.size y+A*D.first.size x*(A*T.size y)) := by
  obtain ⟨w,hw,h⟩ := p.factors.middle _ (p.chain _ hx).1
  obtain ⟨hm,he⟩ := p.sharp_product hr go low high cl hx hy h j
  have ha := zero_le_one.trans p.one
  exact ⟨hm,he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul hw (p.low _ hy) (N.nonneg _ _) ((N.nonneg _ _).trans hw))) (by positivity))⟩

end CNSAV.FEM
