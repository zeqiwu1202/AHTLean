import AHT.Examples.Weak.Spatial
import AHT.Examples.Weak.Unique

/-! Equivalence between the Slutsky restriction on the Fourier
class and the inequality for its uniquely determined weak derivatives.
The representatives can be zero on the boundary. -/
open MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open scoped ENNReal
noncomputable section
namespace AHT.Examples.Shape
open FourierSpace

variable {m : ℕ} {X : Set (ProductPoint m 0)} {p : ℝ} {hp : (m:ℝ) < 2*p}

theorem monotone_iff (hp' : 1 ≤ p) (e : Domain.Sobolev X hp) (i : Fin m) :
    restriction X (Domain.observation X hp e) (.monotonicity i) ↔
    ∀ᵐ x ∂volume.restrict (interior X), 0 ≤ gradient hp' e i x := by
  constructor
  · rintro ⟨a,ha,h⟩
    filter_upwards [h,Weak.unique isOpen_interior ha (gradient_weak hp' e i)] with x hx he
    exact he ▸ hx
  intro h
  exact ⟨_,gradient_weak hp' e i,h⟩

theorem slutsky_iff (hc : IsCompact (closure X)) (hp' : 1 ≤ p)
    (e : Domain.Sobolev X hp) (i j : Fin m) :
    restriction X (Domain.observation X hp e) (.slutsky i j) ↔
    ∀ᵐ x ∂volume.restrict (interior X),
      gradient hp' e i x + exp (Domain.observation X hp e x - price i j x) *
        gradient hp' e j x ≤ 0 := by
  constructor
  · rintro ⟨a,b,ha,hb,_,h⟩
    filter_upwards [ae_mono (Measure.restrict_mono interior_subset le_rfl) h,
      Weak.unique isOpen_interior ha (gradient_weak hp' e i),
      Weak.unique isOpen_interior hb (gradient_weak hp' e j)] with x hx he hf
    rwa [← he,← hf]
  intro h
  let g (k : Fin m) := (interior X).indicator (gradient hp' e k)
  have hw (k : Fin m) :
      Weak volume (interior X) (dir k) (Domain.observation X hp e) (g k) := by
    apply (gradient_weak hp' e k).congr .rfl
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
    exact (Set.indicator_of_mem hx _).symm
  have hi : IntegrableOn (g j) X volume :=
    (((gradient_integrable hc hp' e j).mono_set interior_subset).integrable_indicator
      isOpen_interior.measurableSet).integrableOn
  refine ⟨g i,g j,hw i,hw j,hi,?_⟩
  have he := (ae_restrict_iff' isOpen_interior.measurableSet).mp h
  filter_upwards [ae_restrict_of_ae he] with x hx
  by_cases ht : x ∈ interior X
  · simpa only [g,Set.indicator_of_mem ht] using hx ht
  simp [g,ht]

theorem slutsky_h1 (hc : IsCompact (closure X))
    (e : Domain.Sobolev X hp) (i j : Fin m) (hij : i ≠ j) :
    let f := Domain.observation X hp e
    ∃ a b : Lp ℝ 2 (volume : Measure (ProductPoint m 0)),
      Weak volume (interior X) (dir i) f a ∧
      Weak volume (interior X) (dir j) f b ∧
      IntegrableOn a X volume ∧ IntegrableOn b X volume ∧
      Weak volume (interior X) (dir j) (fun x => exp (f x)) (fun x => exp (f x)*b x) ∧
      (restriction X f (.slutsky i j) ↔ ∀ᵐ x ∂volume.restrict (interior X),
        a x + exp (f x - price i j x) * b x ≤ 0) := by
  have hm : 2 ≤ m := by
    have := i.isLt
    have := j.isLt
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    omega
  have hp' : 1 ≤ p := by
    have : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact ⟨_,_,gradient_weak hp' e i,gradient_weak hp' e j,
    gradient_integrable hc hp' e i,gradient_integrable hc hp' e j,
    gradient_exp hc hp' e j,slutsky_iff hc hp' e i j⟩

end AHT.Examples.Shape
