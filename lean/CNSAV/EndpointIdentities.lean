import CNSAV.EndpointScheme

/-! The physical pressure, exact skew integrals and scalar branches for an actual mixed endpoint solve. -/

namespace CNSAV.Domain
open FEM Spatial MeasureTheory Filter Set
open scoped RealInnerProductSpace ENNReal ContDiff Topology

variable {Ω : Polygon}
open Paper Paper.Partition
variable {κ β A C M r d α G T R ε : ℝ} {e : Element} {B : Radii Ω}
    {l : Level Ω A e} {K : Velocity Ω →L[ℝ] Velocity Ω} {x : Velocity Ω}
    {g : Schedule T α G} {f : ℝ → Velocity Ω}
variable {N i n j : ℕ} {t : ℕ → ℝ} {U Y : ℕ → l.space.mass} {S : ℕ → ℝ}
    {q : Scalar Ω} {v : Velocity Ω} {a w : l.space.mass} {p b : Scalar Ω}

/-- Interpretation of a completed endpoint solve on one interval.
Pressure and the velocity gradient live on the full mesh. -/
def Level.EndpointIdentities (l : Level Ω A e) (j : ℕ) (t : ℕ → ℝ) (T : ℝ)
    (U Y : ℕ → l.space.mass) (S : ℕ → ℝ) (n : ℕ)
    (q : Scalar Ω) (a w : l.space.mass) (p b : Scalar Ω) :=
  let k := t (n+1)-t n
  let θ := velocityWeight j t n
  let σ := scalarStage (savWeight n) (S (n+1)) (S n)
  let β := beta (1/T) t n
  let h := l.transport q (Y n)
  let stageV := stage θ (U (n+1)) (U n)
  let eq := fun r => l.space.pair.Balance k (U (n+1)-U n) stageV ((k*(β*σ)) • h) (k • r)
  rotation Ω (gradQ Ω q)=l.flux (history t U n : l.space.mass) ∧
  (∀ v ∈ l.space.pair.vel, (⟪h,v⟫-⟪advect Ω (rotation Ω (gradQ Ω q)) v,(Y n : Velocity Ω)⟫)/2=
      ⟪h,v⟫) ∧
  Coefficients (θ*k) (savWeight n*k) (1/T) β (S n)
    ⟪h,(stage θ a (U n) : l.space.mass).val⟫ ⟪h,w.val⟫ σ ∧
  S (n+1)=(if n < 2 then σ else 2*σ-S n) ∧
  eq (k⁻¹ • p-(β*σ) • b) ∧ ∃! r, eq r

/-- Verify the advector, skew form, scalar branches and recovered
pressure on every solution of the mixed endpoint equations. -/
theorem Level.EndpointStep.identities (s : l.EndpointStep j t T U Y S n q a w p b)
    (st : Stable l.space.pair A) (ht : 0 < T) (h : PositivePartition N j t) (hn : n < N) :
    l.EndpointIdentities j t T U Y S n q a w p b := by
  obtain ⟨hq,hs⟩ := s
  obtain ⟨hθ,hz⟩ := h.weights hn
  have hk := sub_pos.mpr (h.inc _ hn)
  have hb : 0 < beta (1/T) t n := Real.exp_pos _
  exact ⟨hq.flux,hq.skew (Y n),
    hs.scaled hθ hk (mul_pos hz hk) (one_div_pos.mpr ht).le hb,
    scalar_endpoint S n,hs.pressure st hθ hk⟩

end CNSAV.Domain
