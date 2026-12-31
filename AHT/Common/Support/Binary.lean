import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.Floor

/-! Step 1. Canonical binary expansions use the terminating choice at
dyadic numbers. Every suffix of the interleaved string contains a zero. -/
noncomputable section
open MeasureTheory Real
namespace AHT.Common.Support.Binary

def tail (s : ℕ → Fin 2) (n : ℕ) := ofDigits fun i => s (i+n)

theorem digit_zero {x : ℝ} (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    ∃ m ≥ n, digits x 2 m = 0 := by
  by_contra! hn
  have h : (fun i => digits x 2 (i+n)) = fun _ => Fin.last 1 := by
    funext i
    have hi := hn (i+n) (by omega)
    exact (show ∀ k : Fin 2, k ≠ 0 → k = Fin.last 1 by decide) _ hi
  have e := ofDigits_eq_sum_add_ofDigits (digits x 2) n
  rw [ofDigits_digits (by decide) hx,h,ofDigits_const_last_eq_one,mul_one] at e
  have f := congrArg ((↑(2:ℕ) : ℝ)^n * ·) e
  dsimp only at f
  rw [mul_add,ofDigits_digits_sum_eq hx,mul_inv_cancel₀ (by positivity)] at f
  exact (Nat.lt_floor_add_one _).ne f

theorem tail_lt {s : ℕ → Fin 2} (hs : ∀ n, ∃ m ≥ n, s m = 0) (n : ℕ) :
    tail s n < 1 := by
  obtain ⟨m,hm,hz⟩ := hs n
  unfold tail
  rw [← ofDigits_const_last_eq_one 1]
  apply Summable.tsum_lt_tsum (i := m-n) _ _ summable_ofDigitsTerm summable_ofDigitsTerm
  · intro i
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (show (s (i+n)).val ≤ 1 by omega)
  · simp only [ofDigitsTerm,Nat.sub_add_cancel hm,hz]
    norm_num [Fin.last]

theorem tail_step (s : ℕ → Fin 2) (n : ℕ) :
    2 * tail s n = (s n).val + tail s (n+1) := by
  unfold tail
  rw [ofDigits_eq_sum_add_ofDigits _ 1]
  simp [ofDigitsTerm,add_assoc,add_comm 1 n]
  ring

theorem unique {s t : ℕ → Fin 2} (hs : ∀ n, ∃ m ≥ n, s m = 0)
    (ht : ∀ n, ∃ m ≥ n, t m = 0) (he : ofDigits s = ofDigits t) : s = t := by
  have step (n : ℕ) (h : tail s n = tail t n) : s n = t n ∧ tail s (n+1) = tail t (n+1) := by
    have h₁ : 0 ≤ tail s (n+1) := ofDigits_nonneg _
    have h₂ : 0 ≤ tail t (n+1) := ofDigits_nonneg _
    have e := tail_step s n
    rw [h,tail_step] at e
    have hz : s n = t n := by
      rcases lt_trichotomy (s n).val (t n).val with hl|hl|hl
      · have h' : ((s n).val:ℝ) + 1 ≤ (t n).val := by exact_mod_cast hl
        linarith [tail_lt hs (n+1)]
      · exact Fin.ext hl
      · have h' : ((t n).val:ℝ) + 1 ≤ (s n).val := by exact_mod_cast hl
        linarith [tail_lt ht (n+1)]
    rw [hz] at e
    exact ⟨hz,(add_left_cancel e).symm⟩
  have h (n : ℕ) : tail s n = tail t n := by
    induction n with
    | zero => exact he
    | succ n ih => exact (step n ih).2
  exact funext fun n => (step n (h n)).1

variable {d : ℕ} (hd : 0 < d)

def bits (x : Fin d → ℝ) (n : ℕ) := digits (Real.sigmoid (x ⟨n%d,Nat.mod_lt _ hd⟩)) 2 (n/d)

theorem read (x : Fin d → ℝ) (j : Fin d) (i : ℕ) :
    bits hd x (j.val + d * i) = digits (Real.sigmoid (x j)) 2 i := by
  simp [bits,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hd,
    Nat.mod_eq_of_lt j.isLt,Nat.div_eq_of_lt j.isLt]

theorem zeros (x : Fin d → ℝ) (n : ℕ) : ∃ m ≥ n, bits hd x m = 0 := by
  let j : Fin d := ⟨0,hd⟩
  obtain ⟨i,hi,he⟩ := digit_zero (x := Real.sigmoid (x j))
    ⟨(sigmoid_pos _).le,sigmoid_lt_one _⟩ n
  exact ⟨j.val+d*i,hi.trans ((Nat.le_mul_of_pos_left _ hd).trans (Nat.le_add_left _ _)),
    (read hd x j i).trans he⟩

def encode (x : Fin d → ℝ) : unitInterval :=
  ⟨ofDigits (bits hd x),ofDigits_nonneg _,ofDigits_le_one _⟩

theorem embedding : MeasurableEmbedding (encode hd) := by
  apply Measurable.measurableEmbedding
  · apply Measurable.subtype_mk
    apply continuous_ofDigits.measurable.comp
    apply measurable_pi_lambda
    intro i
    unfold bits digits
    apply (Measurable.of_discrete (f := Fin.ofNat 2)).comp
    fun_prop
  intro x y he
  have h := unique (zeros hd x) (zeros hd y) (congrArg Subtype.val he)
  funext j
  apply Real.sigmoid_injective
  have eq : digits (Real.sigmoid (x j)) 2 = digits (Real.sigmoid (y j)) 2 := by
    funext i
    rw [← read hd x,← read hd y,h]
  have hr (z : ℝ) := ofDigits_digits (b := 2) (x := Real.sigmoid z) (by decide)
    ⟨(sigmoid_pos _).le,sigmoid_lt_one _⟩
  exact (hr _).symm.trans ((congrArg ofDigits eq).trans (hr _))

end AHT.Common.Support.Binary
