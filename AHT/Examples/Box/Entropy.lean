import AHT.Examples.Box.Transfer

/-! Bracketing on a product of arbitrary bounded nondegenerate intervals. -/
open MeasureTheory AHT.LowerBound AHT.Power
noncomputable section
namespace AHT.Examples.Box
open Bump FourierSpace Spectrum Domain
variable {m n k : ℕ} {X : Set (ProductPoint m n)} {p R q : ℝ}
  {hp : ((m+n:ℕ):ℝ) < 2*p} {H : Ball X (flatten m n) hp R} {B : Sides (m+n)}
open Additive SingleIndex Finset

theorem additive_upper (hNP : NicklPoetscher) (hX : Rectangle X B) (hR : 0 ≤ R)
    (hk : 0 < k) {I : Type*} [Fintype I] {s : I → Finset (Fin (m+n))}
    (hs : ∀ i, (s i).card ≤ k)
    (hH : ∀ φ ∈ H.classes.restricted, additive X s φ.val) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy (family H) A (k / p) := by
  haveI : Nonempty H.classes.restricted := H.classes.inhabited.to_subtype
  haveI : Nonempty (normalized H B) := (Set.range_nonempty _).to_subtype
  have hr : 0 ≤ radius B p R := mul_nonneg (Real.sqrt_nonneg _) hR
  obtain ⟨A,hA,he⟩ := additive_entropy (H := normalized H B) (hp := hp) hNP hr (by
    rintro _ ⟨φ,rfl⟩
    exact represent hX φ) hk hs (by
    rintro _ ⟨φ,rfl⟩
    obtain ⟨a,f,hf,he⟩ := hH φ.val φ.property
    refine ⟨a,fun i => f i ∘ fromCube B ∘ clip,?_,?_⟩
    · intro i x y h
      exact hf i (fromCube B (clip x)) (fromCube B (clip y)) (fun j hj => by simp only [fromCube,clip,h j hj])
    funext x
    change φ.val.val (point B x) = _
    rw [he _ (member hX x),point,MeasurableEquiv.apply_symm_apply]
    rfl)
  exact ⟨A,hA,transfer hX he⟩

theorem partial_upper (hNP : NicklPoetscher) (hX : Rectangle X B) (hR : 0 ≤ R)
    (hm : 0 < m) (hH : ∀ φ ∈ H.classes.restricted, partialLinear X φ.val) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy (family H) A (m / p) := by
  apply additive_upper (s := partialBlocks m n) hNP hX hR hm _
    (fun φ hφ => partial_additive (hH φ hφ))
  rintro (_|j)
  · exact card_image_le.trans (by simp)
  simpa [partialBlocks] using hm

theorem single_rep (hX : Rectangle X B)
    (hH : ∀ φ ∈ H.classes.restricted, singleIndex X φ.val) (φ : H.classes.restricted) :
    ∃ (y : Coeff (m+n)) (b : Point (m+n)) (f : ℝ → ℝ),
      ‖y‖ ≤ radius B p R ∧ UnitOne b ∧ Represents hp y b f ∧
      φ.val.val ∘ point B = value hp y ∘ clip := by
  obtain ⟨β,g,hβ,hg⟩ := hH φ.val φ.property
  obtain ⟨y,hy,he⟩ := represent hX φ
  let u := fun i => β i * B.a i
  have hb : 0 < ∑ i, |u i| := by
    by_contra! h
    have hz (i : Fin (m+n)) : β i = 0 :=
      (mul_eq_zero.mp (abs_eq_zero.mp (le_antisymm
        ((single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans h)
        (abs_nonneg _)))).resolve_right (B.pos i).ne'
    simp [hz] at hβ
  let f := fun t => g (index β B.z + t)
  refine ⟨y,fun i => u i / ∑ j, |u j|,fun t => f (t * ∑ j, |u j|),hy,normalized_index hb,?_,he⟩
  intro x hx
  have e := (congrFun he x).symm.trans (hg _ (member hX x))
  simp only [Function.comp_apply,point,MeasurableEquiv.apply_symm_apply,clip_id hx] at e
  refine e.trans (Eq.trans ?_ (rescale hb f x))
  simp only [f,index,fromCube,mul_add,sum_add_distrib,u,mul_assoc]

theorem single_upper (hNP : NicklPoetscher) (hX : Rectangle X B) (hR : 0 ≤ R)
    (hd : 0 < m+n) (hH : ∀ φ ∈ H.classes.restricted, singleIndex X φ.val) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy (family H) A (1 / p) := by
  haveI : Nonempty H.classes.restricted := H.classes.inhabited.to_subtype
  choose y b f hy hb hf he using single_rep hX hH
  have hr : 0 ≤ radius B p R := mul_nonneg (Real.sqrt_nonneg _) hR
  obtain ⟨A,hA,hu⟩ := fourier_entropy hNP hd hr hy hb hf
  refine ⟨A,hA,transfer hX (entropy_mono hu ?_)⟩
  rintro _ ⟨φ,rfl⟩
  exact ⟨φ,(he φ).symm⟩

end AHT.Examples.Box
