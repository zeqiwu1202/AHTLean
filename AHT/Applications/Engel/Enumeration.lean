import AHT.Applications.Engel.Region

/-! NPQIV bounds on each coefficient box. With at most six free indicators,
each pattern is evaluated jointly in the two parts of the statistic. -/
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace AHT.Applications.Engel.Quantile

def residualScore (τ : ℝ) (b : Bool) := (if b then 1 else 0) - τ

namespace Year
variable {n k J : ℕ} (Y : Year n k J) (B : Box k) (τ a : ℝ)

def contribution (i : Fin n) (b : Bool) := residualScore τ b • Y.z i

def diagonalTerm (i : Fin n) (b : Bool) :=
  ‖Y.z i‖^2 / (n:ℝ) * residualScore τ b ^ 2

def aggregate (b : Fin n → Bool) := ∑ i, Y.contribution τ i (b i)

def Q (b : Fin n → Bool) := ‖Y.aggregate τ b‖^2 / (n:ℝ)

def D (b : Fin n → Bool) := ∑ i, Y.diagonalTerm τ i (b i)

def combined (b : Fin n → Bool) := a * Y.Q τ b + (1-a) * Y.D τ b

def objective (x : Fin k → ℝ) := Y.penalty x + Y.combined τ a (Y.indicator x)

def enumerate :=
  univ.inf' univ_nonempty fun b => Y.combined τ a (Y.pattern B b)

theorem enumerate_le {x} (hx : B.Contains x) :
    Y.enumerate B τ a ≤ Y.combined τ a (Y.indicator x) := by
  obtain ⟨b,hb⟩ := Y.realized B x hx
  rw [← hb]
  exact inf'_le _ (mem_univ b)

def lo (j : Fin J) :=
  ∑ i, Y.least B i (fun b => Y.contribution τ i b j)

def hi (j : Fin J) :=
  -∑ i, Y.least B i (fun b => -Y.contribution τ i b j)

theorem component_bounds {x} (hx : B.Contains x) (j : Fin J) :
    Y.lo B τ j ≤ Y.aggregate τ (Y.indicator x) j ∧
    Y.aggregate τ (Y.indicator x) j ≤ Y.hi B τ j := by
  have he (b : Fin n → Bool) : Y.aggregate τ b j = ∑ i, Y.contribution τ i (b i) j := by
    simpa only [EuclideanSpace.inner_single_left,map_one,one_mul] using
      (inner_sum (𝕜 := ℝ) univ (fun i => Y.contribution τ i (b i)) (EuclideanSpace.single j (1:ℝ)))
  rw [he]
  constructor
  · exact sum_le_sum fun i _ => Y.least_le B x hx i (fun b => Y.contribution τ i b j)
  · rw [hi,le_neg,← sum_neg_distrib]
    exact sum_le_sum fun i _ => Y.least_le B x hx i (fun b => -Y.contribution τ i b j)

def qFloor := (∑ j, squareFloor (Y.lo B τ j) (Y.hi B τ j)) / (n:ℝ)

theorem qFloor_le {x} (hx : B.Contains x) :
    Y.qFloor B τ ≤ Y.Q τ (Y.indicator x) := by
  unfold qFloor Q
  rw [EuclideanSpace.norm_sq_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  refine sum_le_sum fun j _ => ?_
  rw [Real.norm_eq_abs,sq_abs]
  exact squareFloor_le (Y.component_bounds B τ hx j).1 (Y.component_bounds B τ hx j).2

def dFloor := ∑ i, Y.least B i (Y.diagonalTerm τ i)

theorem dFloor_le {x} (hx : B.Contains x) :
    Y.dFloor B τ ≤ Y.D τ (Y.indicator x) :=
  sum_le_sum fun i _ => Y.least_le B x hx i (Y.diagonalTerm τ i)

def npqiv :=
  Y.penaltyFloor B +
    if Fintype.card {i // Y.free B i} ≤ 6 then Y.enumerate B τ a
    else a * Y.qFloor B τ + (1-a) * Y.dFloor B τ

theorem npqiv_le {x} (hx : B.Contains x) (ha : a ∈ Set.Ico (0:ℝ) 1) :
    Y.npqiv B τ a ≤ Y.objective τ a x := by
  unfold npqiv objective
  apply add_le_add (Y.penaltyFloor_le B x hx)
  split
  · exact Y.enumerate_le B τ a hx
  · exact add_le_add (mul_le_mul_of_nonneg_left (Y.qFloor_le B τ hx) ha.1)
      (mul_le_mul_of_nonneg_left (Y.dFloor_le B τ hx) (sub_nonneg.mpr ha.2.le))

end Year
end AHT.Applications.Engel.Quantile
