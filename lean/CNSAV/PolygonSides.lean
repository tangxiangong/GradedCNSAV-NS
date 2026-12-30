import CNSAV.SupportRotation
import CNSAV.LineSegment

/-! The finite family of maximal nondegenerate edges covering the polygon boundary. -/

namespace CNSAV.FEM
open Set Metric MeasureTheory Filter Domain
open scoped Topology RealInnerProductSpace
namespace Fan

variable {Ω : Polygon} {S E F K : Set Plane} {u v w x y z c p q : Plane}
    {a b d s t : ℝ} {L H : Plane →L[ℝ] ℝ} {T U : Triangle} {i j : Fin 2}

/-- A geometric side is the entire segment cut out by a support,
with endpoints in the original finite generating set. -/
structure Side (Ω : Polygon) (S E : Set Plane) : Prop where
  /-- The endpoints are distinct. -/
  endpoints : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ E=segment ℝ x y
  /-- The whole face is used, even for redundant collinear generators. -/
  support : ∃ (L : Plane →L[ℝ] ℝ) (d : ℝ),
    Support (closure Ω.region) L d ∧ E={z ∈ closure Ω.region | L z=d}

/-- Only finitely many distinct sides can be generated. -/
theorem sides_finite (Ω : Polygon) (hf : S.Finite) : {E | Side Ω S E}.Finite := by
  refine (hf.image2 (segment ℝ) hf).subset ?_
  intro E hE
  obtain ⟨x,hx,y,hy,_,rfl⟩ := (show Side Ω S E from hE).endpoints
  exact ⟨x,hx,y,hy,rfl⟩

/-- Each closed side belongs to the polygon closure. -/
theorem Side.closed (h : Side Ω S E) : E ⊆ closure Ω.region := by
  obtain ⟨_,_,_,rfl⟩ := h.support
  exact fun _ hx => hx.1

/-- Every point on a side lies outside the open interior. -/
theorem Side.outside (h : Side Ω S E) (hx : x ∈ E) : x ∉ Ω.region := by
  obtain ⟨L,d,hh,rfl⟩ := h.support
  intro hi
  exact (hh.strict (interior_maximal subset_closure Ω.isOpen hi)).ne hx.2

/-- All boundary points, including isolated maximizers of an initial
support, are covered by maximal nondegenerate boundary segments. -/
theorem sides_cover (hf : S.Finite) (hs : closure Ω.region=convexHull ℝ S)
    (hp : p ∈ closure Ω.region) (hn : p ∉ Ω.region) :
    ∃ E, Side Ω S E ∧ p ∈ E := by
  obtain ⟨L,x,y,h,hx,hy,hne,he,he'⟩ := paired hf hs hp hn
  obtain ⟨c,hc⟩ := Ω.nonempty
  obtain ⟨H,_,hh,_,_⟩ := transverse (h.strict (interior_maximal subset_closure Ω.isOpen hc))
  let A := {z ∈ S | L z=L p}
  have hf' : A.Finite := hf.sep _
  have hm : A.Nonempty := ⟨x,hx,he⟩
  obtain ⟨u,hu,h₀⟩ := finite_min hf' hm H
  obtain ⟨v,hv,h₁⟩ := finite_min hf' hm (fun z => -H z)
  obtain ⟨hne',heq⟩ := extremes hh (fun z (hz : z ∈ A) => hz.2)
    (show x ∈ A from ⟨hx,he⟩) (show y ∈ A from ⟨hy,he'⟩) hne hu hv h₀
    (fun z hz => neg_le_neg_iff.mp (h₁ z hz))
  refine ⟨{z ∈ closure Ω.region | L z=L p},⟨⟨u,hu.1,v,hv.1,hne',?_⟩,L,L p,h,rfl⟩,hp,rfl⟩
  rw [hs,level_eq (hs ▸ h),heq]

end Fan

end CNSAV.FEM
