import Mathlib.Topology.ContinuousMap.Compact
import AHT.Applications.Engel.QuantileP

/-! Coefficient boxes, interval arithmetic and the household indicators
in the quantile Engel criterion. The lower endpoint is inclusive for a one. -/
noncomputable section
open Finset
namespace AHT.Applications.Engel.Quantile

structure Box (k : ℕ) where
  lo : Fin k → ℝ
  hi : Fin k → ℝ

variable {k n J : ℕ}

def Box.Contains (B : Box k) (x : Fin k → ℝ) := ∀ j, B.lo j ≤ x j ∧ x j ≤ B.hi j

/-- Linear independence on the observed range bounds the coefficients of
all curves whose shares stay between zero and one on that range. -/
theorem Box.bounded_shares {R : Type} [TopologicalSpace R] [CompactSpace R]
    (V : (Fin k → ℝ) →ₗ[ℝ] C(R, ℝ)) (hv : Function.Injective V) :
    ∃ B : Box k, ∀ x, (∀ t, V x t ∈ Set.Icc (0 : ℝ) 1) → B.Contains x := by
  obtain ⟨K,_,hK⟩ := V.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hv)
  refine ⟨⟨fun _ => -(K : ℝ),fun _ => (K : ℝ)⟩,fun x hx i => ?_⟩
  have h : ‖V x‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (hx t).1]
    exact (hx t).2
  have ha := hK.le_mul_dist x 0
  rw [map_zero,dist_zero_right,dist_zero_right] at ha
  apply abs_le.mp
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans
    (ha.trans (mul_le_of_le_one_right (by positivity) h))

theorem Box.split (B : Box k) (i : Fin k) (s : ℝ) {x} (hx : B.Contains x) :
    (Box.mk B.lo (Function.update B.hi i s)).Contains x ∨
    (Box.mk (Function.update B.lo i s) B.hi).Contains x := by
  rcases le_total (x i) s with h | h
  · left
    intro j
    by_cases e : j = i
    · subst j
      exact ⟨(hx i).1, by simpa using h⟩
    · simpa [Function.update_of_ne e] using hx j
  · right
    intro j
    by_cases e : j = i
    · subst j
      exact ⟨by simpa using h, (hx i).2⟩
    · simpa [Function.update_of_ne e] using hx j

def linear (v x : Fin k → ℝ) := ∑ j, v j * x j

def Box.lower (B : Box k) (v : Fin k → ℝ) :=
  ∑ j, min (v j * B.lo j) (v j * B.hi j)

def Box.upper (B : Box k) (v : Fin k → ℝ) :=
  ∑ j, max (v j * B.lo j) (v j * B.hi j)

theorem Box.bounds {B : Box k} {x} (hx : B.Contains x) (v : Fin k → ℝ) :
    B.lower v ≤ linear v x ∧ linear v x ≤ B.upper v := by
  constructor
  · refine sum_le_sum fun j _ => ?_
    rcases le_total 0 (v j) with h | h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left (hx j).1 h)
    · exact min_le_of_right_le (mul_le_mul_of_nonpos_left (hx j).2 h)
  · refine sum_le_sum fun j _ => ?_
    rcases le_total 0 (v j) with h | h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (hx j).2 h)
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_left (hx j).1 h)

def squareFloor (l u : ℝ) := (max 0 (max l (-u))) ^ 2

theorem squareFloor_le {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    squareFloor l u ≤ x^2 := by
  have h : max 0 (max l (-u)) ≤ |x| :=
    max_le (abs_nonneg _) (max_le (hl.trans (le_abs_self _))
      ((neg_le_neg hu).trans (neg_le_abs _)))
  exact (pow_le_pow_left₀ (le_max_left _ _) h 2).trans_eq (sq_abs x)

/-- Annual instruments and the spline design in coordinates that diagonalize
the penalty. The weights include the annual tuning coefficient. -/
structure Year (n k J : ℕ) where
  z : Fin n → EuclideanSpace ℝ (Fin J)
  design : Fin n → Fin k → ℝ
  y : Fin n → ℝ
  weight : Fin k → ℝ
  nonneg : ∀ j, 0 ≤ weight j

namespace Year
variable (Y : Year n k J) (B : Box k) (x : Fin k → ℝ)

def indicator (i : Fin n) := decide (Y.y i ≤ linear (Y.design i) x)

def free (i : Fin n) : Prop :=
  B.lower (Y.design i) < Y.y i ∧ Y.y i ≤ B.upper (Y.design i)

open scoped Classical in
def pattern (b : {i // Y.free B i} → Bool) (i : Fin n) : Bool :=
  if h : Y.free B i then b ⟨i,h⟩ else decide (Y.y i ≤ B.lower (Y.design i))

theorem fixed (hx : B.Contains x) (i : Fin n) (hf : ¬Y.free B i) :
    Y.indicator x i = decide (Y.y i ≤ B.lower (Y.design i)) := by
  obtain ⟨hl,hu⟩ := Box.bounds hx (Y.design i)
  unfold indicator
  by_cases h : Y.y i ≤ B.lower (Y.design i)
  · simp [h,h.trans hl]
  · have h' : ¬Y.y i ≤ linear (Y.design i) x :=
      fun a => hf ⟨lt_of_not_ge h,a.trans hu⟩
    simp [h,h']

theorem realized (hx : B.Contains x) :
    ∃ b, Y.pattern B b = Y.indicator x := by
  refine ⟨fun i => Y.indicator x i, ?_⟩
  funext i
  by_cases h : Y.free B i
  · simp [pattern,h]
  · simp [pattern,h,Y.fixed B x hx i h]

open scoped Classical in
def least (i : Fin n) (f : Bool → ℝ) :=
  if Y.free B i then min (f false) (f true) else
    f (decide (Y.y i ≤ B.lower (Y.design i)))

theorem least_le (hx : B.Contains x) (i : Fin n) (f : Bool → ℝ) :
    Y.least B i f ≤ f (Y.indicator x i) := by
  by_cases h : Y.free B i
  · rw [least,if_pos h]
    cases Y.indicator x i
    · exact min_le_left _ _
    · exact min_le_right _ _
  · rw [least,if_neg h,Y.fixed B x hx i h]

def penalty := ∑ j, Y.weight j * x j ^ 2

def penaltyFloor := ∑ j, Y.weight j * squareFloor (B.lo j) (B.hi j)

theorem penaltyFloor_le (hx : B.Contains x) : Y.penaltyFloor B ≤ Y.penalty x :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (squareFloor_le (hx j).1 (hx j).2) (Y.nonneg j)

end Year
end AHT.Applications.Engel.Quantile
