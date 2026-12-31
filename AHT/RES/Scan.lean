import AHT.RES.Start

/-! Deterministic RES grid. No monotonicity is required of the instrument count. -/
noncomputable section
open Filter Real
namespace AHT.RES

structure Scan (P : Type*) where
  d : ℕ
  e : ℕ
  K : ℕ → ℕ
  σ : P → ℕ → ℝ
  a : ℝ
  C : ℝ
  ρ : ℝ
  D : ℝ
  c : ℝ
  B : ℝ
  hd : 0 < d
  ha : 0 ≤ a
  hC : 0 < C
  hρ : 0 < ρ
  ρ_lt : ρ < 1
  hD : 0 < D
  hc : 0 < c
  hB : 0 < B
  extra : ∀ j, 0 < j → j < K j
  size : ∀ j, 0 < j → (K j : ℝ) ≤ D * j
  lower : ∀ p j, 0 < j → c ≤ σ p j * (j : ℝ) ^ a
  upper : ∀ p j, 0 < j → σ p j * (j : ℝ) ^ a ≤ B

namespace Scan
variable {P : Type*} (S : Scan P)

def J (n i : ℕ) := start S.d S.e n * 2^i
def k (n i : ℕ) := S.K (S.J n i)
def bar (n : ℕ) := Nat.findGreatest (fun i => S.k n i < n) n
def threshold (n i : ℕ) : ℝ :=
  log (log (n : ℝ)) * (S.C * S.k n i * √(log (S.k n i : ℝ) / n))
def ratio (n : ℕ) (p : P) (i : ℕ) := S.threshold n i / S.σ p (S.J n i)
def cross (n : ℕ) (p : P) (i : ℕ) := i ≤ S.bar n ∧ 1+S.ρ ≤ S.ratio n p i

open Classical in
def plus (n : ℕ) (p : P) :=
  if h : ∃ i, S.cross n p i then Nat.find h else S.bar n

def minus (b n : ℕ) (p : P) := max 1 (S.plus n p - b)
def eligible (n : ℕ) (σhat : ℕ → ℝ) (i : ℕ) :=
  1 ≤ i ∧ S.k n i < n ∧ σhat i ≤ S.threshold n i

/- bar+1 represents the infinite cutoff, retaining all eligible dimensions. -/
open Classical in
def cutoff (n : ℕ) (σhat : ℕ → ℝ) :=
  if h : ∃ i, S.eligible n σhat i then Nat.find h else S.bar n + 1

def slots (n : ℕ) (σhat : ℕ → ℝ) :=
  (Finset.range (S.cutoff n σhat)).filter (fun i => S.k n i < n)

theorem Jpos (n i : ℕ) : 0 < S.J n i := Nat.mul_pos (start_pos ..) (by positivity)

theorem Jreal (n i : ℕ) : (S.J n i : ℝ) = (start S.d S.e n : ℝ) * 2^i := by
  simp [J]
theorem Jnext (n i : ℕ) : (S.J n (i+1) : ℝ) = 2 * S.J n i := by
  rw [Jreal, Jreal, pow_succ]; ring
theorem Jshift (n i b : ℕ) : (S.J n (i+b) : ℝ) = 2^b * (S.J n i : ℝ) := by
  rw [Jreal, Jreal, pow_add]; ring
theorem Jmono (n : ℕ) : StrictMono (S.J n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold J
  exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by decide) (by omega)) (start_pos ..)

theorem Jmin (n i : ℕ) : start S.d S.e n ≤ S.J n i := by
  simpa [J] using (S.Jmono n).monotone (Nat.zero_le i)

theorem logJ (n i : ℕ) :
    log (S.J n i : ℝ) = log (start S.d S.e n : ℝ) + i * log 2 := by
  have := start_pos S.d S.e n
  rw [Jreal, log_mul (by positivity) (by positivity), log_pow]

theorem more (n i : ℕ) : S.J n i < S.k n i := S.extra _ (S.Jpos ..)
theorem few (n i : ℕ) : (S.k n i : ℝ) ≤ S.D * S.J n i := S.size _ (S.Jpos ..)

theorem σpos (n : ℕ) (p : P) (i : ℕ) : 0 < S.σ p (S.J n i) :=
  pos_of_mul_pos_left (S.hc.trans_le (S.lower p _ (S.Jpos n i))) (by positivity)

theorem below_bar {n i : ℕ} (h : S.k n i < n) : i ≤ S.bar n := by
  have h1 : 2^i ≤ S.J n i := Nat.le_mul_of_pos_left _ (start_pos ..)
  have hi := Nat.lt_two_pow_self (n := i)
  have h2 := S.more n i
  exact Nat.le_findGreatest (P := fun j => S.k n j < n) (by omega : i ≤ n) h

theorem bar_order {n i : ℕ} (h : S.k n i < n) :
    S.J n (S.bar n) < n ∧ (n : ℝ) ≤ 2 * S.D * S.J n (S.bar n) := by
  have hi := S.below_bar h
  have hb : S.bar n ≤ n := Nat.findGreatest_le n
  have hk : S.k n (S.bar n) < n :=
    Nat.findGreatest_spec (P := fun j => S.k n j < n) (hi.trans hb) h
  refine ⟨(S.more ..).trans hk, ?_⟩
  have hnext : n ≤ S.k n (S.bar n+1) := le_of_not_gt fun he =>
    Nat.not_succ_le_self _ (S.below_bar he)
  have hf := S.few n (S.bar n+1)
  rw [Jnext] at hf
  exact (Nat.cast_le.mpr hnext).trans (hf.trans_eq (by ring))

variable {S}
theorem first_cross {n : ℕ} {p : P} {i : ℕ} (h : S.cross n p i) :
    S.cross n p (S.plus n p) ∧ S.plus n p ≤ i ∧
      ∀ j < S.plus n p, S.ratio n p j < 1+S.ρ := by
  classical
  have he : ∃ j, S.cross n p j := ⟨i,h⟩
  rw [plus, dif_pos he]
  refine ⟨Nat.find_spec he, Nat.find_min' he h, fun j hj => lt_of_not_ge fun hr => ?_⟩
  exact Nat.find_min he hj ⟨hj.le.trans (Nat.find_spec he).1, hr⟩

variable (S)
theorem dyadic {n : ℕ} {t : ℝ} (h : (start S.d S.e n : ℝ) ≤ t) :
    ∃ i, t ≤ (S.J n i : ℝ) ∧ (S.J n i : ℝ) < 2*t ∧
      ∀ j < i, (S.J n j : ℝ) < t := by
  have h0 := start_pos S.d S.e n
  have he : ∃ i, t ≤ (S.J n i : ℝ) := by
    obtain ⟨i, hi⟩ := exists_nat_gt t
    have hi' : i ≤ S.J n i := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ h0)
    exact ⟨i,hi.le.trans (Nat.cast_le.mpr hi')⟩
  have hm : ∀ j < Nat.find he, (S.J n j : ℝ) < t :=
    fun _ hj => lt_of_not_ge (Nat.find_min he hj)
  refine ⟨_, Nat.find_spec he, ?_, hm⟩
  cases hx : Nat.find he with
  | zero =>
    have ht : 0 < t := lt_of_lt_of_le (by positivity) h
    rw [Jreal, pow_zero, mul_one]; linarith
  | succ j =>
    rw [Jnext]
    exact mul_lt_mul_of_pos_left (hm j (by omega)) (by norm_num)

end Scan
end AHT.RES
