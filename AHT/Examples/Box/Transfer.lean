import AHT.Examples.Box.Pull
import AHT.Examples.Combined

/-! Transfer the brackets without changing their width or their number. -/
open MeasureTheory AHT.LowerBound AHT.Power
noncomputable section
namespace AHT.Examples.Box
open Bump FourierSpace Spectrum Domain
variable {m n k : ℕ} {X : Set (ProductPoint m n)} {p R q : ℝ}
  {hp : ((m+n:ℕ):ℝ) < 2*p} {H : Ball X (flatten m n) hp R} {B : Sides (m+n)}

def Rectangle (X : Set (ProductPoint m n)) (B : Sides (m+n)) :=
  ∀ x, x ∈ X ↔ ∀ i, |toCube B (flatten m n x) i| ≤ 1

def point (B : Sides (m+n)) (x : Point (m+n)) : ProductPoint m n :=
  (flatten m n).symm (fromCube B (clip x))

theorem member (hX : Rectangle X B) (x : Point (m+n)) : point B x ∈ X := by
  rw [hX,point,MeasurableEquiv.apply_symm_apply]
  intro i
  rw [toCube,fromCube,add_sub_cancel_left,mul_div_cancel_left₀ _ (B.pos i).ne']
  exact clip_le x i

def normalized (H : Ball X (flatten m n) hp R) (B : Sides (m+n)) :=
  Set.range (fun φ : H.classes.restricted => φ.val.val ∘ point B)

theorem represent (hX : Rectangle X B) (φ : H.classes.restricted) :
    ∃ y : Coeff (m+n), ‖y‖ ≤ radius B p R ∧ φ.val.val ∘ point B = value hp y ∘ clip := by
  obtain ⟨y,hy,he⟩ := H.classes.subset φ.property
  obtain ⟨v,hv,hf⟩ := representation B hp y.val hy
  refine ⟨v,hv,?_⟩
  funext x
  rw [Function.comp_apply,← he,eval_eq,Set.indicator_of_mem (member hX x),
    point,Function.comp_apply,MeasurableEquiv.apply_symm_apply]
  exact (hf _).symm

theorem transfer (hX : Rectangle X B) {A : ℝ} (he : entropy (normalized H B) A q) :
    entropy (family H) A q := by
  intro ε hε h1
  obtain ⟨c,hc⟩ := he ε hε h1
  let w := toCube B ∘ flatten m n
  have hw : Measurable w :=
    (measurable_pi_lambda _ (fun i => ((measurable_pi_apply i).sub_const (B.z i)).div_const
      (B.a i))).comp (flatten m n).measurable
  have heq (x) (hx : x ∈ X) : point B (w x) = x := by
    rw [point,show w x = toCube B (flatten m n x) from rfl,clip_id ((hX x).mp hx),inverse,
      MeasurableEquiv.symm_apply_apply]
  let T := fun f : Point (m+n) → ℝ => X.indicator (f ∘ w)
  have hm {f : Point (m+n) → ℝ} (hf : Measurable f) : Measurable (T f) :=
    (hf.comp hw).indicator H.domain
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
      obtain ⟨i,hi,hj⟩ := c.covers _ (Set.mem_range_self (f := fun ψ : H.classes.restricted =>
        ψ.val.val ∘ point B) ⟨φ,hφ⟩)
      have hz (x) (hx : x ∉ X) : φ.val x = 0 := by
        obtain ⟨y,_,he⟩ := H.classes.subset hφ
        rw [← he,eval_eq,Set.indicator_of_notMem hx]
      refine ⟨i,?_,?_⟩
      · intro x
        by_cases hx : x ∈ X
        · simpa only [T,Set.indicator_of_mem hx,Function.comp_apply,heq x hx] using hi (w x)
        simp [T,hx,hz x hx]
      intro x
      by_cases hx : x ∈ X
      · simpa only [T,Set.indicator_of_mem hx,Function.comp_apply,heq x hx] using hj (w x)
      simp [T,hx,hz x hx] }
  exact ⟨b,hc⟩

end AHT.Examples.Box
