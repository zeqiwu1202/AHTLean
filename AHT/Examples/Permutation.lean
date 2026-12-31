import AHT.Examples.Transport
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-! # Disjointness of permutation images and the norm of a symmetrized lift -/

open Finset MeasureTheory
noncomputable section
namespace AHT.Examples.Permutation

variable {G X I Y : Type*} [Group G] [MulAction G X]
  {B U Q : Set X} {r : G → I → I} {coord : X → I → Y} {J : I → Set Y}

/-- r(a) i is the source coordinate of row i of permutation matrix a. -/
theorem disjoint_images (hr : Function.Injective r)
    (ha : ∀ a x i, coord (a • x) i = coord x (r a i))
    (hj : ∀ i j, i ≠ j → Disjoint (J i) (J j)) (hQ : ∀ x ∈ Q, ∀ i, coord x i ∈ J i)
    {a b : G} (h : a ≠ b) : Disjoint ((a • ·) '' Q) ((b • ·) '' Q) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  apply h
  apply hr
  funext i
  by_contra hh
  apply Set.disjoint_left.mp (hj _ _ hh) (hQ x hx (r a i))
  change b • y = a • x at he
  rw [← ha,← he,ha]
  exact hQ y hy _

theorem disjoint_union (hd : ∀ a b : G, a ≠ b → Disjoint ((a • ·) '' Q) ((b • ·) '' Q))
    (hu : U ⊆ Q) (hb : B ⊆ Q) (h : Disjoint B U) (a b : G) :
    Disjoint (B ∪ (a • ·) '' B) ((b • ·) '' U) := by
  have aux (g k : G) : Disjoint ((g • ·) '' B) ((k • ·) '' U) := by
    by_cases he : g = k
    · subst k
      rw [Set.disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      exact Set.disjoint_left.mp h hx ((MulAction.injective g he) ▸ hy)
    exact (hd g k he).mono (Set.image_mono hb) (Set.image_mono hu)
  rw [Set.disjoint_union_left]
  exact ⟨by simpa using aux 1 b,aux a b⟩

theorem disjoint_self (hd : ∀ a b : G, a ≠ b → Disjoint ((a • ·) '' Q) ((b • ·) '' Q))
    (hb : B ⊆ Q) (a : G) (ha : a ≠ 1) : Disjoint B ((a • ·) '' B) := by
  have hh := (hd 1 a ha.symm).mono (Set.image_mono hb) (Set.image_mono hb)
  simpa using hh

variable [Fintype G]

theorem localized (hd : ∀ a b : G, a ≠ b → Disjoint ((a • ·) '' Q) ((b • ·) '' Q))
    (hu : U ⊆ Q) (hb : B ⊆ Q) (h : Disjoint B U) (a : G)
    {g : X → ℝ} (hs : ∀ x ∉ U, g x = 0) :
    (∀ b : G, ∀ x, symmetrize G g (b • x) = symmetrize G g x) ∧
    (∀ x ∈ U, symmetrize G g x = g x) ∧
    (∀ x ∈ B ∪ (a • ·) '' B, symmetrize G g x = 0) :=
  ⟨invariant g,fun _ hx => symmetrize_local hs (disjoint_self hd hu) hx,
    fun _ hx => symmetrize_off hs (disjoint_union hd hu hb h a) hx⟩

theorem lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eval : E →ₗ[ℝ] X → ℝ) (g : E) (perm : G → E)
    (h : ∀ a x, eval (perm a) x = eval g (a⁻¹ • x)) (hi : ∀ a, ‖perm a‖ = ‖g‖) :
    ∃ f : E, eval f = symmetrize G (eval g) ∧ ‖f‖ ≤ Fintype.card G * ‖g‖ := by
  refine ⟨∑ a, perm a,?_,?_⟩
  · funext x
    simp only [map_sum,Finset.sum_apply,h,symmetrize]
  · apply (norm_sum_le _ _).trans
    simp [hi]

omit [Fintype G] in
theorem separation [MeasurableSpace X] {μ : Measure X} {a : G} {φ v : X → ℝ}
    (hd : ∀ a b : G, a ≠ b → Disjoint ((a • ·) '' Q) ((b • ·) '' Q))
    (hb : B ⊆ Q) (ha : a ≠ 1) (hm : MeasurableSet B)
    (hμ : MeasurePreserving (a • ·) μ μ) (he : MeasurableEmbedding (a • · : X → X))
    (hs : ∀ x ∈ B, φ (a • x) = φ x) (hz : ∀ x ∉ B, v x = 0)
    (hn : (∫ x in B, |v x| ∂μ) = 1) (hv : IntegrableOn v B μ) {δ : ℝ} (hp : 0 < δ)
    (hi : IntegrableOn (fun x => |φ x - δ * v x|) (B ∪ (a • ·) '' B) μ) :
    δ ≤ ∫ x in B ∪ (a • ·) '' B, |φ x - δ * v x| ∂μ :=
  separated_image hm Set.subset_union_left Set.subset_union_right (disjoint_self hd hb a ha)
    hμ he hs hz hn hv hp hi

end AHT.Examples.Permutation
