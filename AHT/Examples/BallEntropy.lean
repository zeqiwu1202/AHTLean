import AHT.Examples.CubeMarginal
import AHT.Examples.AdditiveBall

/-! Transfer entropy between clipped whole-space representations and the
structural candidates, which are zero off the domain. -/

open MeasureTheory AHT.LowerBound AHT.Power Finset
noncomputable section
namespace AHT.Examples.Domain
open Bump FourierSpace Spectrum Additive

variable {m n k : ℕ} {X : Set (ProductPoint m n)}
    {p R q : ℝ} {hp : ((m+n:ℕ):ℝ) < 2*p}

def isCube (X : Set (ProductPoint m n)) :=
  ∀ x, x ∈ X ↔ ∀ i, |flatten m n x i| ≤ 1

def clipped (H : Ball X (flatten m n) hp R) :=
  {f : Point (m+n) → ℝ | ∃ φ ∈ H.classes.restricted,
    f = φ.val ∘ (flatten m n).symm ∘ clip}

def family (H : Ball X (flatten m n) hp R) :=
  Subtype.val '' H.classes.restricted

variable {H : Ball X (flatten m n) hp R}

theorem clip_mem (hX : isCube X) (x : Point (m+n)) :
    (flatten m n).symm (clip x) ∈ X := by
  rw [hX,MeasurableEquiv.apply_symm_apply]
  exact clip_le x

theorem clipped_rep (hX : isCube X) (f : Point (m+n) → ℝ) (hf : f ∈ clipped H) :
    ∃ y : Coeff (m+n), ‖y‖ ≤ R ∧ f = value hp y ∘ clip := by
  obtain ⟨φ,hφ,rfl⟩ := hf
  obtain ⟨y,hy,he⟩ := H.classes.subset hφ
  refine ⟨y.val,hy,?_⟩
  funext x
  rw [← he,eval_eq]
  simp only [Function.comp_apply,Set.indicator_of_mem (clip_mem hX x),
    MeasurableEquiv.apply_symm_apply]

theorem clipped_nonempty (H : Ball X (flatten m n) hp R) : Nonempty (clipped H) := by
  obtain ⟨φ,hφ⟩ := H.classes.inhabited
  exact ⟨⟨_,φ,hφ,rfl⟩⟩

theorem clip_transfer (hX : isCube X) {A : ℝ} (he : entropy (clipped H) A q) :
    entropy (family H) A q := by
  intro ε hε h1
  obtain ⟨c,hc⟩ := he ε hε h1
  let T := fun f : Point (m+n) → ℝ => X.indicator (f ∘ flatten m n)
  have hm {f : Point (m+n) → ℝ} (hf : Measurable f) : Measurable (T f) :=
    (hf.comp (flatten m n).measurable).indicator H.domain
  let b : Cover (family H) ε := {
    Index := c.Index
    bracket := fun i => ⟨T (c.bracket i).lo,T (c.bracket i).hi,
      hm (c.bracket i).lo_meas,hm (c.bracket i).hi_meas⟩
    ordered := by
      intro i x
      by_cases hx : x ∈ X
      · simp only [T,Set.indicator_of_mem hx,Function.comp_apply]
        exact c.ordered i _
      simp [T,hx]
    width := by
      intro i x
      by_cases hx : x ∈ X
      · simp only [T,Set.indicator_of_mem hx,Function.comp_apply]
        exact c.width i _
      simp [T,hx,hε.le]
    covers := by
      rintro _ ⟨φ,hφ,rfl⟩
      obtain ⟨i,hi,hj⟩ := c.covers _ ⟨φ,hφ,rfl⟩
      have hz (x) (hx : x ∉ X) : φ.val x = 0 := by
        obtain ⟨y,_,he⟩ := H.classes.subset hφ
        rw [← he,eval_eq,Set.indicator_of_notMem hx]
      refine ⟨i,?_,?_⟩
      · intro x
        by_cases hx : x ∈ X
        · simpa only [T,Set.indicator_of_mem hx,Function.comp_apply,clip_id ((hX x).mp hx),
            MeasurableEquiv.symm_apply_apply] using hi (flatten m n x)
        simp [T,hx,hz x hx]
      intro x
      by_cases hx : x ∈ X
      · simpa only [T,Set.indicator_of_mem hx,Function.comp_apply,clip_id ((hX x).mp hx),
          MeasurableEquiv.symm_apply_apply] using hj (flatten m n x)
      simp [T,hx,hz x hx] }
  exact ⟨b,hc⟩

variable {I : Type*} [Fintype I] {s : I → Finset (Fin (m+n))}

theorem additive_upper (hNP : NicklPoetscher) (hX : isCube X) (hR : 0 ≤ R)
    (hk : 0 < k) (hs : ∀ i, (s i).card ≤ k)
    (hH : ∀ φ ∈ H.classes.restricted, additive X s φ.val) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy (family H) A (k / p) := by
  haveI := clipped_nonempty H
  obtain ⟨A,hA,he⟩ := additive_entropy (H := clipped H) hNP hR (clipped_rep hX) hk hs (by
    rintro _ ⟨φ,hφ,rfl⟩
    obtain ⟨a,f,hf,he⟩ := hH φ hφ
    refine ⟨a,fun i => f i ∘ clip,?_,?_⟩
    · intro i x y h
      exact hf i (clip x) (clip y) (fun j hj => by simp only [clip,h j hj])
    funext x
    simpa only [Function.comp_apply,MeasurableEquiv.apply_symm_apply,sumBlocks] using
      he _ (clip_mem hX x))
  exact ⟨A,hA,clip_transfer hX he⟩

def partialBlocks (m n : ℕ) (i : Option (Fin n)) : Finset (Fin (m+n)) :=
  i.elim (firstBlock m n) fun j => {j.natAdd m}

theorem partial_additive {φ : ProductPoint m n → ℝ} (hφ : partialLinear X φ) :
    additive X (partialBlocks m n) φ := by
  obtain ⟨g,β,he⟩ := hφ
  let f : Option (Fin n) → Point (m+n) → ℝ :=
    fun i => i.elim (g ∘ initial m n) fun j x => β j * x (j.natAdd m)
  refine ⟨0,f,?_,?_⟩
  · rintro (_|j)
    · exact depends_initial g
    intro x y h
    exact congrArg (β j * ·) (h _ (mem_singleton_self _))
  intro x hx
  simp [sumBlocks,Fintype.sum_option,f,initial_flat,right,he x hx]

theorem partial_upper (hNP : NicklPoetscher) (hX : isCube X) (hR : 0 ≤ R)
    (hm : 0 < m) (hH : ∀ φ ∈ H.classes.restricted, partialLinear X φ.val) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy (family H) A (m / p) := by
  apply additive_upper (s := partialBlocks m n) hNP hX hR hm _
    (fun φ hφ => partial_additive (hH φ hφ))
  rintro (_|j)
  · exact card_image_le.trans (by simp)
  simpa [partialBlocks] using hm

end AHT.Examples.Domain
