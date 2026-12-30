import CNSAV.Elements
import CNSAV.NonlinearLoad

/-! Polynomial degrees of the unprojected transported load and of
its RT correction. Local differentiation uses the weak derivative
on the polygon, not a continuity assumption across cell interfaces. -/

namespace CNSAV.FEM
open Spatial
open scoped RealInnerProductSpace

variable {W M Q H V : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {X : Fields W} {K P : W →L[ℝ] W} {J : H ≃L[ℝ] V} {ι : V →ₗᵢ[ℝ] W}
    {C A h : ℝ}
open Set MeasureTheory Filter
variable {Ω : Polygon} {n k : ℕ} {mesh : Triangulation Ω n h A}
    {F : Forms X P M Q} {E : Pair F J ι} {Y : Pressures Q} {D : W →L[ℝ] W}
variable {e : Element} {L : Coordinates W Q} {u v w : W}

/-- Identification of L² representatives and weak derivatives, including
the ordinary component formula for an advective derivative. -/
structure CoordinateRules (Ω : Polygon) (X : Fields W) (L : Coordinates W Q) : Prop where
  /-- Representatives respect subtraction almost everywhere. -/
  sub : ∀ v w, L.value (v-w) =ᵐ[volume] L.value v-L.value w
  /-- Coordinate weak derivatives in the open polygon. -/
  derivative : ∀ w ∈ X.dir, ∀ i j, Partial Ω.region (axis j) (fun x => L.value w x i)
    (fun x => L.gradient w x (i,j))
  /-- Integrability of the zero-extended gradient components. -/
  integral : ∀ w ∈ X.dir, ∀ i j, Integrable (fun x => L.gradient w x (i,j))
  /-- Physical components of (v·∇)w. -/
  adv : ∀ v ∈ X.bounded, ∀ w ∈ X.dir, ∀ i,
    (fun x => L.value (X.adv v w) x i) =ᵐ[volume]
      (fun x => L.value v x 0*L.gradient w x (i,0)+L.value v x 1*L.gradient w x (i,1))

omit [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] in
/-- Polynomial degree after taking a difference of mass representatives. -/
theorem CoordinateRules.difference (b : CoordinateRules Ω X L)
    (hu : PiecePoly mesh k (L.value u)) (hv : PiecePoly mesh k (L.value v)) :
    PiecePoly mesh k (L.value (u-v)) := by
  intro i j
  obtain ⟨p,hp,he⟩ := (hu.sub hv) i j
  refine ⟨p,hp,EventuallyEq.trans ?_ he⟩
  exact (ae_restrict_of_ae (b.sub u v)).mono (fun _ h => congrArg (fun x : Plane => x j) h)

omit [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] in
/-- Derivation of a fixed polynomial degree for the elementwise
convection, before projection. -/
theorem CoordinateRules.convection (b : CoordinateRules Ω X L)
    (hv : v ∈ X.bounded) (hw : w ∈ X.dir)
    (pv : PiecePoly mesh 3 (L.value v)) (pw : PiecePoly mesh 3 (L.value w)) :
    PiecePoly mesh 6 (L.value (X.adv v w)) := by
  intro i j
  obtain ⟨p,hp,ep⟩ := pv i 0
  obtain ⟨q,hq,eq⟩ := pv i 1
  have h (k : Fin 2) := (b.derivative w hw j k).polynomial
    (b.integral w hw j k) (mesh.inside i) (pw i j)
  obtain ⟨a,ha,ea⟩ := h 0
  obtain ⟨c,hc,ec⟩ := h 1
  exact ⟨_,(hp.mul ha).add (hq.mul hc),EventuallyEq.trans (ae_restrict_of_ae (b.adv _ hv _ hw j))
    ((ep.mul ea).add (eq.mul ec))⟩

/-- All differences used to correct the RT advection have degree
bounded by three on every open triangle. -/
theorem Spaces.correction (s : Spaces E Y L mesh e) (b : CoordinateRules Ω X L)
    (rt : RTProjection L mesh P D) (hv : v ∈ E.vel) :
    PiecePoly mesh 3 (L.value (D v-v)) :=
  b.difference ((rt.localShape v).quadratic.mono (by decide)) (s.cubic hv)

/-- Bound on the polynomial degree of the nonlinear RT correction. -/
theorem Spaces.product (s : Spaces E Y L mesh e) (b : CoordinateRules Ω X L)
    (rt : RTProjection L mesh P D) (hv : v ∈ E.vel) (hw : w ∈ E.vel)
    (hb : D v-v ∈ X.bounded) : PiecePoly mesh 6 (L.value (X.adv (D v-v) w)) :=
  b.convection hb (E.dir hw) (s.correction b rt hv) (s.cubic hw)

omit [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] in
/-- Contractivity of the RT projection on the full mass space. -/
theorem RTProjection.mass (rt : RTProjection L mesh P D) (x : W) : ‖D x‖ ≤ ‖x‖ := by
  have h := rt.test x _ (rt.localShape x) (rt.solenoidal _)
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
  nlinarith only [h,real_inner_le_norm x (D x),norm_nonneg x,norm_nonneg (D x)]

omit [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] in
/-- Best approximation by the RT mass projection against any admissible
competitor, including the canonical moment interpolant. -/
theorem RTProjection.best (rt : RTProjection L mesh P D) (x : W)
    (hv : RTShape mesh (L.value v)) (hs : P v=v) : ‖x-D x‖ ≤ ‖x-v‖ := by
  have he := rt.test x _ (rt.localShape x) (rt.solenoidal _)
  have hv' := rt.test x _ hv hs
  have h := norm_add_sq_real (x-D x) (D x-v)
  rw [sub_add_sub_cancel,inner_sub_right,he,hv'] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [h,sq_nonneg ‖D x-v‖]

omit [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] in
/-- Piecewise boundedness and continuous solenoidality supply the
structural RT facts for the spatial comparison. -/
theorem RTProjection.flux (rt : RTProjection L mesh P D)
    (bounded : ∀ v, PiecePoly mesh 3 (L.value v) → v ∈ X.bounded) : Flux X P D :=
  ⟨rt.mass,rt.solenoidal,fun x => bounded _ ((rt.localShape x).quadratic.mono (by decide))⟩

end CNSAV.FEM
