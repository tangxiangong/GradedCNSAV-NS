import CNSAV.PolygonSecond

/-! Ordinary Sobolev orders of vector fields, including integers and orders above two. -/

namespace CNSAV.Domain
open FEM Set
variable {Ω : Polygon} {u : Velocity Ω} {r s : ℝ}

/-- Add one order of interior weak derivatives to the velocity class X.
Both directional derivatives are velocities and their X norms are summed
with the full first norm. No boundary condition enters this construction. -/
noncomputable def derivativeClass (Ω : Polygon) (X : ClassNorm (Velocity Ω)) :
    ClassNorm (Velocity Ω) where
  space := first Ω ⊓ ⨅ j : Fin 2, X.space.comap (derivative Ω j)
  size v := firstNorm v+X.size (derivative Ω 0 v)+X.size (derivative Ω 1 v)
  nonneg v := add_nonneg (add_nonneg ((firstClass Ω).nonneg _) (X.nonneg _)) (X.nonneg _)
  add v hv w hw := by
    have h (j : Fin 2) : derivative Ω j v ∈ X.space :=
      (Submodule.mem_iInf (fun k => X.space.comap (derivative Ω k))).mp hv.2 j
    have h' (j : Fin 2) : derivative Ω j w ∈ X.space :=
      (Submodule.mem_iInf (fun k => X.space.comap (derivative Ω k))).mp hw.2 j
    rw [map_add,map_add]
    have e : firstNorm (v+w) ≤ firstNorm v+firstNorm w :=
      (firstClass Ω).add _ hv.1 _ hw.1
    linarith only [e,X.add _ (h 0) _ (h' 0),X.add _ (h 1) _ (h' 1)]
  neg v hv := by
    have h (j : Fin 2) : derivative Ω j v ∈ X.space :=
      (Submodule.mem_iInf (fun k => X.space.comap (derivative Ω k))).mp hv.2 j
    rw [map_neg,map_neg,X.neg _ (h 0),X.neg _ (h 1)]
    simp only [firstNorm,norm_neg,map_neg]
  zero := by simp [firstNorm,X.zero]

/-- Unrestricted order 1+n+r for a natural n and 0 ≤ r < 1. At an
integer order the lowest derivative has the ordinary H¹ norm. At
a noninteger the last gradient uses the intrinsic fractional norm. -/
noncomputable def derivativeTower (Ω : Polygon) (r : ℝ) : ℕ → ClassNorm (Velocity Ω)
  | 0 => if r=0 then firstClass Ω else (sobolev Ω r).high
  | n+1 => derivativeClass Ω (derivativeTower Ω r n)

/-- The velocity Sobolev class of positive real order s on Ω.
Orders below one use the mass difference quotient. Higher orders
apply the quotient only to the highest weak derivatives, and
integer orders require only the ordinary derivatives in L². -/
noncomputable def positiveOrder (Ω : Polygon) (s : ℝ) : ClassNorm (Velocity Ω) :=
  if s < 1 then (sobolev Ω s).low
  else derivativeTower Ω (s-1-⌊s-1⌋₊) ⌊s-1⌋₊

private theorem tower_first (n : ℕ) (h : u ∈ (derivativeTower Ω r n).space) :
    u ∈ first Ω ∧ firstNorm u ≤ (derivativeTower Ω r n).size u := by
  cases n with
  | zero =>
    rw [derivativeTower] at h ⊢
    split at h
    · rename_i hr
      rw [if_pos hr]
      exact ⟨h,le_rfl⟩
    · rename_i hr
      rw [if_neg hr]
      exact ⟨h.1,high_first _ _⟩
  | succ n =>
    rw [derivativeTower] at h ⊢
    have hp := (derivativeTower Ω r n).nonneg
    exact ⟨h.1,(le_add_of_nonneg_right (hp _)).trans (le_add_of_nonneg_right (hp _))⟩

/-- A field of order s ≥ 1 has an interior weak gradient, controlled
with constant one by the chosen sum norm. -/
theorem positiveOrder_first (hs : 1 ≤ s) (h : u ∈ (positiveOrder Ω s).space) :
    u ∈ first Ω ∧ firstNorm u ≤ (positiveOrder Ω s).size u := by
  rw [positiveOrder,if_neg (not_lt.mpr hs)] at h ⊢
  exact tower_first _ h

private theorem tower_second (n : ℕ) (h : u ∈ (derivativeTower Ω r (n+1)).space) :
    u ∈ fullSecond Ω ∧ strongNorm u ≤ (derivativeTower Ω r (n+1)).size u := by
  rw [derivativeTower] at h ⊢
  have h' (j : Fin 2) : derivative Ω j u ∈ (derivativeTower Ω r n).space :=
    (Submodule.mem_iInf (fun i => (derivativeTower Ω r n).space.comap
      (derivative Ω i))).mp h.2 j
  have hb (j : Fin 2) := tower_first n (h' j)
  have hg (j : Fin 2) : ‖grad Ω (derivative Ω j u)‖ ≤
      (derivativeTower Ω r n).size (derivative Ω j u) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hb j).2
  exact ⟨⟨h.1,(Submodule.mem_iInf (fun i => (first Ω).comap (derivative Ω i))).mpr
      fun j => (hb j).1⟩,
    add_le_add (add_le_add le_rfl (hg 0)) (hg 1)⟩

/-- In the interpolation range, the general definition gives exactly
the original intrinsic high class, with the same norm. -/
theorem positiveOrder_high (Ω : Polygon) (hr : r ∈ Ioo (0:ℝ) 1) :
    positiveOrder Ω (1+r)=(sobolev Ω r).high := by
  have hf : ⌊r⌋₊=0 := Nat.floor_eq_zero.mpr hr.2
  simp only [positiveOrder,if_neg (by linarith [hr.1] : ¬1+r < 1),add_sub_cancel_left,
    hf,Nat.cast_zero,sub_zero,derivativeTower,if_neg hr.1.ne']

/-- Every positive surplus r gives the polygonal embedding of
H^{1+r} into the physical L∞ space, including all higher integer
and noninteger orders. The constant does not depend on a mesh. -/
theorem positiveOrder_embedding (Ω : Polygon) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ (positiveOrder Ω (1+r)).space,
      v ∈ bounded Ω ∧ normAt 0 v ≤ C*(positiveOrder Ω (1+r)).size v := by
  simp only [positiveOrder,if_neg (by linarith : ¬1+r < 1),add_sub_cancel_left]
  have aux (n : ℕ) (hn : ⌊r⌋₊=n) :
      ∃ C : ℝ, 0 < C ∧ ∀ v ∈ (derivativeTower Ω (r-n) n).space,
        v ∈ bounded Ω ∧ normAt 0 v ≤ C*(derivativeTower Ω (r-n) n).size v := by
    cases n with
    | zero =>
      have hu := Nat.lt_floor_add_one r
      rw [hn,Nat.cast_zero,zero_add] at hu
      simp only [Nat.cast_zero,sub_zero,derivativeTower,if_neg hr.ne']
      exact polygon_high_embedding Ω ⟨hr,hu⟩
    | succ n =>
      obtain ⟨C,hc,hh⟩ := polygon_second_embedding Ω
      refine ⟨C,hc,?_⟩
      intro v hv
      obtain ⟨hv',he⟩ := tower_second n hv
      exact ⟨(hh v hv').1,(hh v hv').2.trans (mul_le_mul_of_nonneg_left he hc.le)⟩
  exact aux _ rfl

end CNSAV.Domain
