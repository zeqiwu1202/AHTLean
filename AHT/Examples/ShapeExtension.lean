import AHT.Examples.Perturbation
import AHT.Examples.Lift

/-! # The shape examples as local extensions of the structural class -/

open MeasureTheory AHT.LowerBound Real
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Shape
open Bump Slutsky

inductive Rule (m : ℕ) where
  | nonnegativity
  | monotonicity (i : Fin m)
  | convexity (i : Fin m)
  | supermodularity
  | slutsky (i j : Fin m)

variable {m : ℕ} {l : Point m →L[ℝ] ℝ} {c η : ℝ} {U : Set (Point m)}
  {size : (Point m → ℝ) → ℝ}

def axis (i : Fin m) : Point m := Pi.single i 1

def Satisfies (f : Point m → ℝ) : Rule m → Prop
  | .nonnegativity => ∀ x, 0 ≤ f x
  | .monotonicity i => ∀ x, 0 ≤ derivative f (axis i) x
  | .convexity i => ∀ x, 0 ≤ derivative (derivative f (axis i)) (axis i) x
  | .supermodularity => ∀ i j : Fin m, i < j →
      ∀ x, 0 ≤ derivative (derivative f (axis j)) (axis i) x
  | .slutsky i j => ∀ x, derivative f (axis i) x +
      exp (x i + f x - x j) * derivative f (axis j) x ≤ 0

def Sign (η : ℝ) : Rule m → Prop
  | .slutsky .. => η < 0
  | _ => 0 < η

def Controls (g : Point m → ℝ) (r : ℝ) : Rule m → Prop
  | .nonnegativity => True
  | .monotonicity i => ∀ x, |derivative g (axis i) x| ≤ r
  | .convexity i => ∀ x, |derivative (derivative g (axis i)) (axis i) x| ≤ r
  | .supermodularity => ∀ i j : Fin m, i < j →
      ∀ x, |derivative (derivative g (axis j)) (axis i) x| ≤ r
  | .slutsky i j => (∀ x, |derivative g (axis i) x| ≤ r) ∧
      ∀ x, |derivative g (axis j) x| ≤ r

theorem stability {k : Rule m} (hl : ∀ i, l (axis i) = 1)
    (hη : Sign η k) (hc : IsCompact (closure U)) (hne : U.Nonempty)
    (hU : ∀ x ∈ closure U, c < l x) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ U →
      (∀ x, 0 ≤ g x) → Controls g r k → Satisfies (baseline l c η + g) k := by
  have hη' : η ≠ 0 := by
    cases k <;> simp only [Sign] at hη <;> linarith
  obtain ⟨r,hr,h⟩ := margin hc (hne.mono subset_closure) hU hη'
  have h1 (x : Point m) (hx : x ∈ U) := (h x (subset_closure hx)).1
  have h2 (x : Point m) (hx : x ∈ U) := (h x (subset_closure hx)).2
  refine ⟨r, hr, ?_⟩
  intro g hd hs hn hb
  have hd2 : ContDiff ℝ 2 g :=
    hd.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hd1 : ContDiff ℝ 1 g := hd2.of_le (by norm_num)
  cases k with
  | nonnegativity => exact pos_value hη hn
  | monotonicity i => exact pos_first (hl i) hη h1 hd1 hb hs
  | convexity i => exact pos_second (hl i) (hl i) hη h2 hd2 hb hs
  | supermodularity =>
    exact fun i j hij => pos_second (hl i) (hl j) hη h2 hd2 (hb i j hij) hs
  | slutsky i j =>
    exact fun x => slutsky (hl i) (hl j) hη h1 hd1 hb.1 hb.2 hs x _

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  {Q : Rectangle μ U} {B τ L : ℝ} {H : Baseline Q B τ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] X → ℝ}
  {K : Classes (Candidates X B)} (I : Interior H K A)

def extension {k : Rule m} (hl : ∀ i, l (axis i) = 1) (hη : Sign η k)
    (hc : IsCompact (closure U)) (hne : U.Nonempty) (hU : ∀ x ∈ closure U, c < l x)
    (hD : ∀ x ∈ Q.geo, l (Q.π x) < c) (hh : H.h.val = baseline l c η ∘ Q.π)
    (hL : 0 < L) (hr : Lift.Restriction Q A size L)
    (hsize : ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∀ r : ℝ, size g ≤ r → Controls g r k)
    (hk : ∀ φ ∈ K.full, ∀ f : Point m → ℝ, ContDiff ℝ ∞ f →
      φ.val = f ∘ Q.π → Satisfies f k → φ ∈ K.restricted) :
    LocalExtension I size := by
  have hs := stability hl hη hc hne hU
  refine Lift.build I hL (Classical.choose_spec hs).1 ?_
  intro g hd hcg hg hn hb
  obtain ⟨e,he,hg'⟩ := hr g hd hcg hg
  refine ⟨e,hg',fun x _ => congrFun he x,?_,?_⟩
  · intro x hx
    rw [he,Function.comp_apply]
    apply image_eq_zero_of_notMem_tsupport
    exact fun hy => (hD x hx).not_ge (hU _ (subset_closure (hg hy))).le
  intro φ hφ hφ'
  apply hk φ hφ (baseline l c η + g) (baseline_smooth.add hd)
  · rw [hφ',hh,he]
    rfl
  exact (Classical.choose_spec hs).2 g hd hg hn (hsize g hd hcg hg _ hb)

end AHT.Examples.Shape
