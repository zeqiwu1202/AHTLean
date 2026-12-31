import AHT.Size.Graph
import AHT.Size.Marginal

/-! # From single graph products to the full expansion in Lemma B.12 -/

open MeasureTheory Finset Real
noncomputable section
namespace AHT.Size.Graph

variable {α : Type*} [LinearOrder α]

/-- Conditions on a single product. Each kernel appears with its
smaller index first. The common dimension factor K/J is absorbed into B. -/
structure Patterns (s : Finset α) (F : Quad α → ℝ) (J B : ℝ) : Prop where
  leaf : ∀ q ∈ quads s, ∀ v, (vertices q).count v = 1 → F q = 0
  four : ∀ t ∈ powersetCard 4 s, ∀ q ∈ survive t, F q = if repeated q then J^2 else J
  three : ∀ t ∈ powersetCard 3 s, ∀ q ∈ survive t, |F q| ≤ B * J^2
  two : ∀ t ∈ powersetCard 2 s, ∀ q ∈ survive t, |F q| ≤ B * J^3

def contrib (s : Finset α) (F : Quad α → ℝ) (j : ℕ) :=
  16 * ∑ t ∈ powersetCard j s, ∑ q ∈ survive t, F q

variable {s : Finset α} {F : Quad α → ℝ} {J B : ℝ}

theorem Patterns.leading (h : Patterns s F J B) :
    contrib s F 4 = 288 * (s.card.choose 4 : ℝ) * J ^ 2 + 1152 * (s.card.choose 4 : ℝ) * J := by
  have he (t : Finset α) (ht : t ∈ powersetCard 4 s) :
      (∑ q ∈ survive t, F q) = 18 * J ^ 2 + 72 * J := by
    obtain ⟨h1, h2⟩ := four_vertices (mem_powersetCard.mp ht).2
    have hrep (q : Quad α) (hq : q ∈ (survive t).filter repeated) : F q = J ^ 2 := by
      rw [h.four t ht q (mem_filter.mp hq).1, if_pos (mem_filter.mp hq).2]
    have hcycle (q : Quad α) (hq : q ∈ (survive t).filter (fun q => ¬repeated q)) : F q = J := by
      rw [h.four t ht q (mem_filter.mp hq).1, if_neg (mem_filter.mp hq).2]
    rw [← sum_filter_add_sum_filter_not _ repeated, sum_congr rfl hrep, sum_congr rfl hcycle,
      sum_const, sum_const, h1, h2, nsmul_eq_mul, nsmul_eq_mul]
    norm_num
  rw [contrib, sum_congr rfl he, sum_const, card_powersetCard, nsmul_eq_mul]
  ring

theorem remainder {j m : ℕ} {C : ℝ}
    (hk : ∀ t : Finset α, t.card = j → (survive t).card = m)
    (h : ∀ t ∈ powersetCard j s, ∀ q ∈ survive t, |F q| ≤ C) :
    |contrib s F j| ≤ 16 * (s.card.choose j : ℝ) * m * C := by
  have hr (t : Finset α) (ht : t ∈ powersetCard j s) :
      |∑ q ∈ survive t, F q| ≤ m * C := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (h t ht)).trans (le_of_eq ?_))
    rw [sum_const, hk t (mem_powersetCard.mp ht).2, nsmul_eq_mul]
  rw [contrib, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hr))
    (by norm_num : (0 : ℝ) ≤ 16)).trans (le_of_eq ?_)
  rw [sum_const, card_powersetCard, nsmul_eq_mul]
  ring

theorem Patterns.expansion (h : Patterns s F J B) :
    Moments.Expansion s.card J B
      (16 * (∑ q ∈ quads s, F q) / ((s.card : ℝ) ^ 4 * J ^ 2)) := by
  refine ⟨contrib s F 3, contrib s F 2, ?_, ?_, ?_⟩
  · rw [← h.leading, group_by_support _ _ h.leaf]
    simp only [contrib, sum_insert, mem_insert, mem_singleton, sum_singleton,
      show (2:ℕ) ≠ 3 by decide, show (2:ℕ) ≠ 4 by decide, show (3:ℕ) ≠ 4 by decide,
      not_false_eq_true, or_self]
    ring
  · refine (remainder (fun _ => three_vertices) h.three).trans (le_of_eq ?_)
    norm_num
    ring
  · refine (remainder (fun _ => two_vertices) h.two).trans (le_of_eq ?_)
    norm_num
    ring


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A quadruple product uses the four slots in their original order. -/
def product (H : Edge α → Ω → ℝ) (q : Quad α) (ω : Ω) :=
  H q.1 ω * (H q.2.1 ω * (H q.2.2.1 ω * H q.2.2.2 ω))

def statistic (s : Finset α) (H : Edge α → Ω → ℝ) (J : ℝ) (ω : Ω) :=
  2 * (∑ e ∈ edges s, H e ω) / (s.card * √J)

theorem ordered_pairs (s : Finset α) (f : Edge α → ℝ)
    (h : ∀ i j, f (i,j) = f (j,i)) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f (i,j)) = 2 * ∑ e ∈ edges s, f e := by
  have he : (∑ e ∈ edges s, f e) =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then f (i,j) else 0 := by
    rw [edges, sum_filter, sum_product]
  have ht : (∑ i ∈ s, ∑ j ∈ s, if j < i then f (i,j) else 0) =
      ∑ i ∈ s, ∑ j ∈ s, if i < j then f (i,j) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by rw [h]))
  rw [he, two_mul, ← congrArg (fun x => x +
    (∑ i ∈ s, ∑ j ∈ s, if i < j then f (i,j) else 0)) ht, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_distrib, ← sum_erase_add _ _ hi]
  simp only [lt_self_iff_false, if_false, add_zero]
  apply sum_congr rfl
  intro j hj
  rcases (mem_erase.mp hj).1.lt_or_gt with hlt|hgt
  · simp [hlt, hlt.not_gt]
  · simp [hgt, hgt.not_gt]

omit [MeasurableSpace Ω] in
theorem product_sum (s : Finset α) (H : Edge α → Ω → ℝ) (ω : Ω) :
    (∑ e ∈ edges s, H e ω) ^ 4 = ∑ q ∈ quads s, product H q ω := by
  simp only [quads, sum_product, product, ← mul_sum, ← sum_mul]
  ring

theorem integral_fourth {H : Edge α → Ω → ℝ}
    (hi : ∀ q ∈ quads s, Integrable (product H q) P) (hJ : 0 ≤ J) :
    (∫ ω, (statistic s H J ω)^4 ∂P) =
      16 * (∑ q ∈ quads s, ∫ ω, product H q ω ∂P) / ((s.card : ℝ) ^ 4 * J ^ 2) := by
  have he (ω : Ω) : statistic s H J ω ^ 4 =
      16 * (∑ q ∈ quads s, product H q ω) / ((s.card : ℝ)^4 * J^2) := by
    rw [statistic, div_pow, mul_pow, mul_pow, product_sum, show (√J)^4 = J^2 by
      rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, sq_sqrt hJ]]
    norm_num
  simp_rw [he]
  rw [integral_div, integral_const_mul, integral_finsetSum _ hi]

theorem from_products {n : ℕ} {E : Experiment} {i : ℕ} {H : Edge (Fin n) → E.Ω → ℝ}
    (hJ : 0 ≤ J) (hi : ∀ q ∈ quads univ, Integrable (product H q) E.P)
    (ho : E.oracle i = statistic univ H J)
    (h : Patterns univ (fun q => ∫ ω, product H q ω ∂E.P) J B) :
    Moments.Expansion n J B (Marginal.fourth E i) := by
  rw [Marginal.fourth, ho, integral_fourth hi hJ]
  simpa only [card_univ, Fintype.card_fin] using h.expansion

end AHT.Size.Graph
