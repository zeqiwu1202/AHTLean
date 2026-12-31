import AHT.Applications.Design.Symmetric

/-! For fixed regressors, linear contrasts of the recovered qualities
have exactly one zero. The inverse-demand inputs are stated before the
contrast is introduced. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Market

variable {X : Type}

/-- Properties used from connected substitution and the outside-good
condition. The two functions recover qualities 1 and 2 with all prices
and competitor log share ratios held fixed. -/
structure Inverse (X : Type) where
  first : X → ℝ → ℝ
  second : X → ℝ → ℝ
  continuous₁ : ∀ x, Continuous (first x)
  continuous₂ : ∀ x, Continuous (second x)
  increasing : ∀ x, StrictMono (first x)
  onto : ∀ x, Function.Surjective (first x)
  difference : ∀ x, Monotone (fun y => first x y - second x y)

namespace Inverse

variable (D : Inverse X) {r : ℝ}

def gap (r : ℝ) (x : X) (y : ℝ) := D.first x y - r * D.second x y

theorem mix (x : X) (r y : ℝ) :
    D.gap r x y = (1-r)*D.first x y + r*(D.first x y-D.second x y) := by
  unfold gap
  ring

theorem strict (x : X) (hr : r ∈ Ico (0:ℝ) 1) : StrictMono (D.gap r x) := by
  intro a b hab
  rw [mix,mix]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (D.increasing x hab) (sub_pos.mpr hr.2))
    (mul_le_mul_of_nonneg_left (D.difference x hab.le) hr.1)

theorem crossing (x : X) (hr : r ∈ Ico (0:ℝ) 1) :
    ∃! y, D.gap r x y = 0 := by
  have hc : Continuous (D.gap r x) :=
    (D.continuous₁ x).sub (continuous_const.mul (D.continuous₂ x))
  let A := r * (D.first x 0 - D.second x 0)
  let B := -A / (1-r)
  obtain ⟨a,ha⟩ := D.onto x B
  have he : (1-r) * D.first x a + A = 0 := by
    rw [ha,show B = -A/(1-r) from rfl,mul_div_cancel₀ _ (sub_pos.mpr hr.2).ne',neg_add_cancel]
  have h₁ : D.gap r x (min a 0) ≤ 0 := by
    rw [mix]
    refine le_trans ?_ he.le
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((D.increasing x).monotone (min_le_left a 0))
        (sub_nonneg.mpr hr.2.le))
      (mul_le_mul_of_nonneg_left (D.difference x (min_le_right a 0)) hr.1)
  have h₂ : 0 ≤ D.gap r x (max a 0) := by
    rw [mix]
    exact he.symm.le.trans (add_le_add
      (mul_le_mul_of_nonneg_left ((D.increasing x).monotone (le_max_left a 0))
        (sub_nonneg.mpr hr.2.le))
      (mul_le_mul_of_nonneg_left (D.difference x (le_max_right a 0)) hr.1))
  obtain ⟨y,hy⟩ := intermediate_value_univ _ _ hc (show (0:ℝ) ∈ Icc _ _ from ⟨h₁,h₂⟩)
  exact ⟨y,hy,fun _ h => (D.strict x hr).injective (h.trans hy.symm)⟩

def target (hr : r ∈ Ico (0:ℝ) 1) (x : X) := (D.crossing x hr).choose

theorem target_eq (hr : r ∈ Ico (0:ℝ) 1) (x : X) : D.gap r x (D.target hr x) = 0 :=
  (D.crossing x hr).choose_spec.1

theorem threshold (hr : r ∈ Ico (0:ℝ) 1) (x : X) (y : ℝ) :
    y ≤ D.target hr x ↔ D.first x y ≤ r * D.second x y := by
  rw [← (D.strict x hr).le_iff_le,D.target_eq,gap,sub_nonpos]

theorem two_targets {s : ℝ} (hr : r ∈ Ico (0:ℝ) 1) (hs : s ∈ Ico (0:ℝ) 1)
    (x : X) (y : ℝ) (ha : r*D.second x y < D.first x y) (hb : D.first x y < s*D.second x y) :
    D.target hr x < y ∧ y < D.target hs x := by
  rw [← (D.strict x hr).lt_iff_lt,← (D.strict x hs).lt_iff_lt (a := y),target_eq,target_eq]
  exact ⟨sub_pos.mpr ha,sub_neg.mpr hb⟩

end Inverse
end Market
end AHT.Applications.Design
