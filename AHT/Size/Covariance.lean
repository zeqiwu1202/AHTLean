import AHT.Size.Transfer

/-! # Counting overlapping ordered pairs for Lemma B.11 -/

open Finset MeasureTheory
noncomputable section
namespace AHT.Size.Overlap

variable {n : ℕ}

abbrev same (i k l m : Fin n) := i = l ∧ k = m ∨ i = m ∧ k = l

def meet (i k l m : Fin n) := i = l ∨ i = m ∨ k = l ∨ k = m

def delta (i j : Fin n) : ℝ := if i = j then 1 else 0

theorem delta_nonneg (i j : Fin n) : 0 ≤ delta i j := by
  unfold delta
  split <;> norm_num

def weight (i k l m : Fin n) (A B C : ℝ) :=
  A + B * (delta i l + delta i m + delta k l + delta k m) +
    C * (delta i l * delta k m + delta i m * delta k l)

theorem majorize {i k l m : Fin n} {x A B C : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (heq : same i k l m → x ≤ C)
    (hshared : ¬same i k l m → meet i k l m → x ≤ A + B)
    (hdis : ¬meet i k l m → x ≤ A) :
    x ≤ weight i k l m A B C := by
  have h1 := delta_nonneg i l
  have h2 := delta_nonneg i m
  have h3 := delta_nonneg k l
  have h4 := delta_nonneg k m
  unfold weight
  by_cases h : same i k l m
  · have hu : 1 ≤ delta i l * delta k m + delta i m * delta k l := by
      rcases h with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
      · simp only [delta, if_true, mul_one]
        exact le_add_of_nonneg_right (mul_nonneg h2 h3)
      · simp only [delta, if_true, mul_one]
        exact le_add_of_nonneg_left (mul_nonneg h1 h4)
    exact (heq h).trans ((le_mul_of_one_le_right hc hu).trans (le_add_of_nonneg_left
      (by positivity)))
  have hv : 0 ≤ C * (delta i l * delta k m + delta i m * delta k l) := by positivity
  by_cases h' : meet i k l m
  · have hu : 1 ≤ delta i l + delta i m + delta k l + delta k m := by
      rcases h' with h'|h'|h'|h'
      · have hz : delta i l = 1 := if_pos h'
        linarith
      · have hz : delta i m = 1 := if_pos h'
        linarith
      · have hz : delta k l = 1 := if_pos h'
        linarith
      · have hz : delta k m = 1 := if_pos h'
        linarith
    exact (hshared h h').trans ((add_le_add_right (le_mul_of_one_le_right hb hu) A).trans
      (le_add_of_nonneg_right hv))
  exact (hdis h').trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right hv))

theorem row (i k : Fin n) (A B C : ℝ) :
    (∑ l, ∑ m, weight i k l m A B C) = (n : ℝ) ^ 2 * A + 4 * n * B + 2 * C := by
  have hd (i : Fin n) : (∑ l, delta i l) = 1 := by simp [delta]
  simp only [weight, sum_add_distrib, ← mul_sum, ← sum_mul, hd, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem count (A B C : ℝ) :
    (∑ i : Fin n, ∑ k, ∑ l, ∑ m, weight i k l m A B C) =
      (n : ℝ) ^ 4 * A + 4 * (n : ℝ) ^ 3 * B + 2 * (n : ℝ) ^ 2 * C := by
  simp only [row, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def second (H : Fin n → Fin n → Ω → ℝ) (P : Measure Ω) (i k l m : Fin n) :=
  ∫ ω, H i k ω * H l m ω ∂P

def scaled (H : Fin n → Fin n → Ω → ℝ) (d : ℝ) (ω : Ω) :=
  (∑ i, ∑ k, H i k ω) / d

theorem expand (H : Fin n → Fin n → Ω → ℝ)
    (hI : ∀ i k l m, Integrable (fun ω => H i k ω * H l m ω) P) (d : ℝ) :
    Integrable (fun ω => scaled H d ω ^ 2) P ∧
    (∫ ω, scaled H d ω ^ 2 ∂P) = (∑ i, ∑ k, ∑ l, ∑ m, second H P i k l m) / d ^ 2 := by
  have hs (ω : Ω) : scaled H d ω ^ 2 =
      (∑ i, ∑ k, ∑ l, ∑ m, H i k ω * H l m ω) / d ^ 2 := by
    rw [scaled, div_pow, sq]
    simp only [sum_mul]
    simp only [mul_sum]
  have h1 i k l := integrable_finsetSum univ (fun m _ => hI i k l m)
  have h2 i k := integrable_finsetSum univ (fun l _ => h1 i k l)
  have h3 i := integrable_finsetSum univ (fun k _ => h2 i k)
  simp_rw [hs]
  refine ⟨(integrable_finsetSum univ (fun i _ => h3 i)).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum univ (fun i _ => h3 i)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum univ (fun k _ => h2 i k)]
  apply sum_congr rfl
  intro k _
  rw [integral_finsetSum univ (fun l _ => h1 i k l)]
  apply sum_congr rfl
  intro l _
  exact integral_finsetSum univ (fun m _ => hI i k l m)

/-- Give the kernel zero entries on the diagonal. The inputs are bounds on
the raw product moment in the three possible overlap configurations. -/
theorem sum_bound (H : Fin n → Fin n → Ω → ℝ)
    (hI : ∀ i k l m, Integrable (fun ω => H i k ω * H l m ω) P)
    {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (heq : ∀ i k l m, same i k l m → second H P i k l m ≤ C)
    (hshared : ∀ i k l m, ¬same i k l m → meet i k l m → second H P i k l m ≤ A + B)
    (hdis : ∀ i k l m, ¬meet i k l m → second H P i k l m ≤ A)
    (d : ℝ) :
    (∫ ω, scaled H d ω ^ 2 ∂P) ≤
      ((n : ℝ)^4 * A + 4 * (n : ℝ)^3 * B + 2 * (n : ℝ)^2 * C) / d ^ 2 := by
  rw [(expand H hI d).2, ← count]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact sum_le_sum fun i _ => sum_le_sum fun k _ => sum_le_sum fun l _ => sum_le_sum fun m _ =>
    majorize ha hb hc (heq i k l m) (hshared i k l m) (hdis i k l m)

theorem second_bound (H : Fin n → Fin n → Ω → ℝ)
    (hI : ∀ i k l m, Integrable (fun ω => H i k ω * H l m ω) P)
    {J w C : ℝ} (hn : 0 < n) (hj : 0 < J) (hw : 0 < w) (hc : 0 ≤ C)
    (heq : ∀ i k l m, same i k l m → second H P i k l m ≤ C * J / √(n : ℝ))
    (hshared : ∀ i k l m, ¬same i k l m → meet i k l m →
      second H P i k l m ≤ C / (n : ℝ)^2 + C / n)
    (hdis : ∀ i k l m, ¬meet i k l m → second H P i k l m ≤ C / (n : ℝ)^2) :
    (∫ ω, scaled H (n * w * √J) ω ^ 2 ∂P) ≤
      C / w ^ 2 * (5 / J + 2 / √(n : ℝ)) := by
  refine (sum_bound H hI (by positivity : 0 ≤ C / (n : ℝ)^2)
    (by positivity : 0 ≤ C / n) (by positivity : 0 ≤ C * J / √(n : ℝ))
    heq hshared hdis _).trans (le_of_eq ?_)
  rw [mul_pow, Real.sq_sqrt hj.le]
  field_simp
  ring

/-- For the degenerate kernel of Lemma B.12, only two ordered copies of
each off-diagonal edge survive. -/
theorem degenerate_second (H : Fin n → Fin n → Ω → ℝ)
    (hI : ∀ i k l m, Integrable (fun ω => H i k ω * H l m ω) P)
    {J : ℝ} (hn : 0 < n) (hj : 0 < J)
    (hedge : ∀ i k l m, second H P i k l m =
      if i = k then 0 else if same i k l m then J else 0) :
    (∫ ω, scaled H (n * √J) ω ^ 2 ∂P) = 2 * ((n : ℝ) - 1) / n := by
  have he (i k : Fin n) (hik : i ≠ k) (l m : Fin n) :
      second H P i k l m = J * (delta i l * delta k m + delta i m * delta k l) := by
    rw [hedge i k l m, if_neg hik]
    unfold delta same
    split_ifs <;> grind
  have hδ (i : Fin n) : (∑ l, delta i l) = 1 := by simp [delta]
  have hrow (i k : Fin n) : (∑ l, ∑ m, second H P i k l m) =
      if i = k then 0 else 2 * J := by
    by_cases h : i = k
    · simp [hedge, h]
    · simp only [if_neg h, he i k h, sum_add_distrib, ← mul_sum, ← sum_mul, hδ]
      ring
  have hi (i : Fin n) : (∑ k, ∑ l, ∑ m, second H P i k l m) =
      ((n : ℝ) - 1) * (2 * J) := by
    simp_rw [hrow]
    rw [← sum_erase_add _ _ (mem_univ i), if_pos rfl, add_zero]
    have h : (∑ k ∈ univ.erase i, if i = k then (0 : ℝ) else 2 * J) =
        ∑ _k ∈ univ.erase i, 2 * J :=
      sum_congr rfl (fun _ hk => if_neg (mem_erase.mp hk).1.symm)
    rw [h, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  rw [(expand H hI _).2]
  simp_rw [hi]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt hj.le]
  field_simp

end AHT.Size.Overlap
