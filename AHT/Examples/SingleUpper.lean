import AHT.Examples.LinkEntropy
import AHT.Examples.BallEntropy
import AHT.Examples.SingleBall

/-! Uniform bracketing of the single-index submodel of the structural ball. -/

open MeasureTheory AHT.LowerBound AHT.Power Finset
noncomputable section
namespace AHT.Examples.Domain
open Bump FourierSpace Spectrum SingleIndex

variable {m n d : ℕ} {X : Set (ProductPoint m n)}
    {p R : ℝ} {hp : ((m+n:ℕ):ℝ) < 2*p}
    {H : Ball X (flatten m n) hp R}

theorem direction_pos {β : Point d} (hb : (∑ i, β i ^ 2) = 1) :
    0 < ∑ i, |β i| := by
  by_contra! h
  have he (i : Fin d) : β i = 0 := abs_eq_zero.mp
    (le_antisymm ((single_le_sum (f := fun i => |β i|) (fun _ _ => abs_nonneg _)
      (mem_univ i)).trans h) (abs_nonneg _))
  simp [he] at hb

theorem single_rep (hX : isCube X)
    (hH : ∀ φ ∈ H.classes.restricted, singleIndex X φ.val)
    (φ : Candidates (ProductPoint m n) (FourierSpace.bound hp R))
    (hφ : φ ∈ H.classes.restricted) :
    ∃ (y : Coeff (m+n)) (b : Point (m+n)) (f : ℝ → ℝ),
      ‖y‖ ≤ R ∧ UnitOne b ∧ Represents hp y b f ∧
      φ.val ∘ (flatten m n).symm ∘ clip = value hp y ∘ clip := by
  obtain ⟨β,g,hβ,hg⟩ := hH φ hφ
  obtain ⟨y,hy,he⟩ := clipped_rep (H := H) hX _ ⟨φ,hφ,rfl⟩
  have hb := direction_pos hβ
  refine ⟨y,fun i => β i / ∑ j, |β j|,fun t => g (t * ∑ j, |β j|),
    hy,normalized_index hb,?_,he⟩
  intro x hx
  have he' := congrFun he x
  have hg' := hg _ (clip_mem hX x)
  simp only [Function.comp_apply,MeasurableEquiv.apply_symm_apply,clip_id hx] at he' hg'
  exact he'.symm.trans (hg'.trans (rescale hb g x))

theorem single_upper (hNP : NicklPoetscher) (hX : isCube X) (hR : 0 ≤ R)
    (hd : 0 < m+n) (hH : ∀ φ ∈ H.classes.restricted, singleIndex X φ.val) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy (family H) A (1 / p) := by
  haveI : Nonempty H.classes.restricted := H.classes.inhabited.to_subtype
  choose y b f hy hb hf he using fun φ : H.classes.restricted =>
    single_rep hX hH φ.val φ.property
  obtain ⟨A,hA,he'⟩ := fourier_entropy hNP hd hR hy hb hf
  refine ⟨A,hA,clip_transfer hX (entropy_mono he' ?_)⟩
  rintro _ ⟨φ,hφ,rfl⟩
  exact ⟨⟨φ,hφ⟩,(he ⟨φ,hφ⟩).symm⟩

end AHT.Examples.Domain
