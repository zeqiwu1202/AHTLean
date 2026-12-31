import AHT.Size.Transfer

/-! # Four-edge patterns and the standardized fourth moment in Lemma B.12 -/

open MeasureTheory ProbabilityTheory Real Finset
noncomputable section
namespace AHT.Size.Moments

abbrev Edge := ℕ × ℕ

def edges4 : List Edge := [(1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]
def edges3 : List Edge := [(1,2), (1,3), (2,3)]

/-- Every orientation of the four unordered edges has the same moment. -/
def assignments (edges : List Edge) (test : Edge → Edge → Edge → Edge → Bool) : ℕ :=
  2 ^ 4 * (edges.map fun a => (edges.map fun b => (edges.map fun c =>
    edges.countP (test a b c)).sum).sum).sum

def degree (a b c d : Edge) (i : ℕ) : ℕ :=
  [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2].count i

def four (a b c d : Edge) : Bool :=
  [1, 2, 3, 4].all (fun i => 2 ≤ degree a b c d i)

def three (a b c d : Edge) : Bool :=
  [1, 2, 3].all (fun i => 2 ≤ degree a b c d i)

def repeatedFirst (a b c d : Edge) : Bool := a == b || a == c || a == d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem disjoint_count :
    assignments edges4 (fun a b c d => four a b c d && repeatedFirst a b c d) = 288 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem cycle_count :
    assignments edges4 (fun a b c d => four a b c d && !repeatedFirst a b c d) = 1152 := by
  decide +kernel

theorem three_count : assignments edges3 three = 864 := by decide +kernel

theorem two_count : assignments [(1, 2)] (fun _ _ _ _ => true) = 16 := by decide

theorem choose_four {n : ℕ} (hn : 4 ≤ n) :
    24 * (n.choose 4 : ℝ) = n * ((n : ℝ) - 1) * (n - 2 : ℝ) * (n - 3 : ℝ) := by
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.descFactorial_eq_factorial_mul_choose n 4)
  rw [show Nat.factorial 4 = 24 by decide] at h
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.cast_mul, Nat.cast_one,
    Nat.sub_zero, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_ofNat] at h
  linarith

theorem variance {n J : ℝ} (hn : 0 < n) (hJ : 0 < J) :
    2 * n * (n - 1) * J / (n * √J) ^ 2 = 2 * (n - 1) / n := by
  rw [mul_pow, sq_sqrt hJ.le]
  field_simp

/-- Error of the leading term relative to three times the squared variance. -/
theorem disjoint_error {n : ℕ} (hn : 4 ≤ n) :
    |288 * (n.choose 4 : ℝ) / (n : ℝ)^4 - 3 * (2 * ((n : ℝ) - 1) / n) ^ 2| ≤
      48 / (n : ℝ) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (0 : ℝ) < n := by linarith
  have hx : 288 * (n.choose 4 : ℝ) / (n : ℝ)^4 - 3 * (2 * ((n : ℝ) - 1) / n) ^ 2 =
      -(12 * (n - 1 : ℝ) * (4 * n - 6) / (n : ℝ) ^ 3) := by
    field_simp
    linarith only [choose_four hn]
  rw [hx, abs_neg, abs_of_nonneg (by
    have h1 : (0 : ℝ) ≤ n - 1 := by linarith
    have h2 : (0 : ℝ) ≤ 4 * n - 6 := by linarith
    positivity)]
  field_simp
  linarith

theorem cycle_error {n : ℕ} (hn : 4 ≤ n) {J : ℝ} (hJ : 0 < J) :
    |1152 * (n.choose 4 : ℝ) / ((n : ℝ)^4 * J)| ≤ 48 / J := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) ≤ n - 1 := by linarith
  have h2 : (0 : ℝ) ≤ n - 2 := by linarith
  have h3 : (0 : ℝ) ≤ n - 3 := by linarith
  rw [abs_of_nonneg (by positivity)]
  have hu : (n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ) ≤ (n : ℝ)^4 := by
    calc
      _ ≤ (n : ℝ) * n * n * n := by gcongr <;> linarith
      _ = _ := by ring
  field_simp
  linarith only [choose_four hn, hu]

/-- The contributions with three and two vertices are left as sums T and D.
The bounds use K ≤ C J, absorbing the fixed dimension ratio into B. -/
structure Expansion (n : ℕ) (J B M : ℝ) : Prop where
  terms : ∃ T D : ℝ,
    M = (288 * (n.choose 4 : ℝ) * J ^ 2 + 1152 * (n.choose 4 : ℝ) * J + T + D) /
      ((n : ℝ) ^ 4 * J ^ 2) ∧
    |T| ≤ 864 * (n.choose 3 : ℝ) * B * J ^ 2 ∧
    |D| ≤ 16 * (n.choose 2 : ℝ) * B * J ^ 3

theorem abs_three {n : ℕ} {J B T : ℝ} (hn : (0 : ℝ) < n) (hJ : 0 < J) (hB : 0 ≤ B)
    (hT : |T| ≤ 864 * (n.choose 3 : ℝ) * B * J ^ 2) :
    |T / ((n : ℝ) ^ 4 * J ^ 2)| ≤ 864 * B / n := by
  have hu : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast Nat.choose_le_pow n 3
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 4 * J ^ 2)]
  refine (div_le_div_of_nonneg_right hT (by positivity)).trans ?_
  calc
    _ ≤ 864 * (n : ℝ) ^ 3 * B * J ^ 2 / ((n : ℝ) ^ 4 * J ^ 2) := by gcongr
    _ = _ := by field_simp

theorem abs_two {n : ℕ} {J B D : ℝ} (hn : (0 : ℝ) < n) (hJ : 0 < J) (hj : J ≤ n)
    (hB : 0 ≤ B) (hD : |D| ≤ 16 * (n.choose 2 : ℝ) * B * J ^ 3) :
    |D / ((n : ℝ) ^ 4 * J ^ 2)| ≤ 16 * B / n := by
  have hu : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow n 2
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 4 * J ^ 2)]
  refine (div_le_div_of_nonneg_right hD (by positivity)).trans ?_
  calc
    _ ≤ 16 * (n : ℝ) ^ 2 * B * J ^ 3 / ((n : ℝ) ^ 4 * J ^ 2) := by gcongr
    _ = 16 * B * J / (n : ℝ)^2 := by field_simp
    _ ≤ 16 * B * n / (n : ℝ)^2 := by gcongr
    _ = _ := by field_simp


theorem variance_ge {n : ℝ} (hn : 2 ≤ n) : 1 ≤ 2 * (n - 1) / n := by
  rw [le_div_iff₀ (by linarith : 0 < n)]
  linarith

/-- Fourth-moment rate after using J ≤ n and K ≤ C J. -/
theorem fourth {n : ℕ} {J B M : ℝ} (hn : 4 ≤ n) (hJ : 0 < J)
    (hj : J ≤ n) (hB : 0 ≤ B) (h : Expansion n J B M) :
    |M / (2 * ((n : ℝ) - 1) / n) ^ 2 - 3| ≤ (96 + 880 * B) / J := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  let v := 2 * ((n : ℝ) - 1) / n
  have hv : 1 ≤ v ^ 2 := one_le_pow₀ (variance_ge (by linarith : (2 : ℝ) ≤ n))
  have hp : 0 < v ^ 2 := zero_lt_one.trans_le hv
  obtain ⟨T, D, he, hT, hD⟩ := h.terms
  have he' : M - 3 * v ^ 2 =
      (288 * (n.choose 4 : ℝ) / (n : ℝ)^4 - 3 * v^2) +
      1152 * (n.choose 4 : ℝ) / ((n : ℝ)^4 * J) +
      T / ((n : ℝ) ^ 4 * J ^ 2) + D / ((n : ℝ) ^ 4 * J ^ 2) := by
    rw [he]
    field_simp
    ring
  have h1 := (disjoint_error hn).trans (div_le_div_of_nonneg_left (by norm_num) hJ hj)
  have h2 := cycle_error hn hJ
  have h3 := (abs_three hn' hJ hB hT).trans (div_le_div_of_nonneg_left (by positivity) hJ hj)
  have h4 := (abs_two hn' hJ hj hB hD).trans (div_le_div_of_nonneg_left (by positivity) hJ hj)
  have hadd {a b c d : ℝ} (h : |a| ≤ c) (h' : |b| ≤ d) : |a + b| ≤ c + d :=
    (abs_add_le _ _).trans (add_le_add h h')
  change |M / v ^ 2 - 3| ≤ _
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp]
  refine (div_le_self (abs_nonneg _) hv).trans ?_
  rw [mul_comm (v ^ 2) 3, he']
  exact (hadd (hadd (hadd h1 h2) h3) h4).trans (le_of_eq (by ring))

/-- If Y is the square of a projection or a norm, the second moment of Y
is controlled by its pointwise upper bound and its first moment. -/
theorem bounded_second {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {K : ℝ} (hi : Integrable Y P) (h : ∀ ω, Y ω ∈ Set.Icc (0 : ℝ) K) :
    (∫ ω, (Y ω)^2 ∂P) ≤ K * ∫ ω, Y ω ∂P := by
  have hu (ω : Ω) : (Y ω)^2 ≤ K * Y ω := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (h ω).2 (h ω).1
  have hint : Integrable (fun ω => Y ω ^ 2) P :=
    (hi.const_mul K).mono' (hi.aestronglyMeasurable.pow 2)
      (Filter.Eventually.of_forall (fun ω => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Y ω))] using hu ω))
  rw [← integral_const_mul]
  exact integral_mono hint (hi.const_mul K) hu

end AHT.Size.Moments
