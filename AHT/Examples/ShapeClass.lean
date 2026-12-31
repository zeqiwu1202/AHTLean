import AHT.Examples.Domain
import AHT.Examples.Chain

/-! The five shape restrictions on the structural domain, with derivatives
understood weakly on its interior. The Slutsky restriction uses derivatives
of the structural function itself. -/

open MeasureTheory Real AHT.LowerBound
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Shape
open Bump Slutsky

variable {m : ℕ} {X : Set (ProductPoint m 0)} {k : Rule m}
    {φ : ProductPoint m 0 → ℝ} {f : Point m → ℝ}

scoped instance productHaar {m n : ℕ} :
    (volume : Measure (ProductPoint m n)).IsAddHaarMeasure := by
  change (volume.prod volume : Measure (ProductPoint m n)).IsAddHaarMeasure
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Point m)) (volume : Measure (Point n))

def dir (i : Fin m) : ProductPoint m 0 := (axis i,0)

def price (i j : Fin m) : ProductPoint m 0 →L[ℝ] ℝ :=
  (diffCoord i j).comp (ContinuousLinearMap.fst ℝ _ _)

def restriction (X : Set (ProductPoint m 0)) (φ : ProductPoint m 0 → ℝ) : Rule m → Prop
  | .nonnegativity => ∀ x ∈ X, 0 ≤ φ x
  | .monotonicity i => Valid volume (interior X) (dir i) (dir i) φ .slope
  | .convexity i => Valid volume (interior X) (dir i) (dir i) φ .second
  | .supermodularity => ∀ i j : Fin m, i < j →
      Valid volume (interior X) (dir j) (dir i) φ .second
  | .slutsky i j => ∃ a b : ProductPoint m 0 → ℝ,
      Weak volume (interior X) (dir i) φ a ∧ Weak volume (interior X) (dir j) φ b ∧
      IntegrableOn b X volume ∧
      ∀ᵐ x ∂volume.restrict X, a x + exp (φ x - price i j x) * b x ≤ 0

def admissible : Rule m → Prop
  | .supermodularity => ∃ i j : Fin m, i < j
  | .slutsky i j => i ≠ j
  | _ => True

theorem weak_fst (hd : ContDiff ℝ ∞ f) (hφ : Set.EqOn φ (f ∘ Prod.fst) X) (i : Fin m) :
    Weak volume (interior X) (dir i) φ (derivative f (axis i) ∘ Prod.fst) := by
  have h1 : ContDiff ℝ 1 f := hd.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
  have h : ContDiff ℝ 1 (f ∘ (Prod.fst : ProductPoint m 0 → Point m)) :=
    h1.comp contDiff_fst
  apply (Weak.smooth h).congr
  · exact (ae_restrict_mem isOpen_interior.measurableSet).mono
      fun _ hx => (hφ (interior_subset hx)).symm
  filter_upwards with x
  have he := ((h1.differentiable one_ne_zero x.1).hasFDerivAt.comp x
    (ContinuousLinearMap.fst ℝ (Point m) (Point 0)).hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ Prod.fst) x (dir i) = _
  rw [he]
  rfl

theorem second_fst (hd : ContDiff ℝ ∞ f) (hφ : Set.EqOn φ (f ∘ Prod.fst) X)
    (i j : Fin m) (h : ∀ x, 0 ≤ derivative (derivative f (axis j)) (axis i) x) :
    Valid volume (interior X) (dir j) (dir i) φ .second := by
  have hd' : ContDiff ℝ ∞ (derivative f (axis j)) :=
    (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact ⟨_,_,weak_fst hd hφ j,weak_fst hd' (Set.eqOn_refl _ _) i,
    Filter.Eventually.of_forall fun x => h x.1⟩

theorem restrict_smooth (hX : MeasurableSet X) (hc : IsCompact (closure X))
    (hd : ContDiff ℝ ∞ f) (hφ : Set.EqOn φ (f ∘ Prod.fst) X) (h : Satisfies f k) :
    restriction X φ k := by
  cases k with
  | nonnegativity =>
    intro x hx
    rw [hφ hx]
    exact h x.1
  | monotonicity i =>
    exact ⟨_,weak_fst hd hφ i,Filter.Eventually.of_forall fun x => h x.1⟩
  | convexity i => exact second_fst hd hφ i i h
  | supermodularity => exact fun i j hij => second_fst hd hφ i j (h i j hij)
  | slutsky i j =>
    refine ⟨_,_,weak_fst hd hφ i,weak_fst hd hφ j,?_,?_⟩
    · have h1 : ContDiff ℝ 1 f :=
        hd.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))
      exact (((cont h1 (axis j)).comp continuous_fst).continuousOn.integrableOn_compact hc).mono_set
        subset_closure
    filter_upwards [ae_restrict_mem hX] with x hx
    rw [hφ hx]
    change derivative f (axis i) x.1 + exp (f x.1 - (x.1 j - x.1 i)) *
      derivative f (axis j) x.1 ≤ _
    rw [show f x.1 - (x.1 j - x.1 i) = x.1 i + f x.1 - x.1 j by ring]
    exact h x.1

end AHT.Examples.Shape
