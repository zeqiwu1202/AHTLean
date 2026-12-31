import AHT.Common.BRS.Relative

/-! Uniform finite inequalities for the local dimension losses and the jump
at the cutoff. The factor 100 is a fixed choice of relative tolerance. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}

structure Accurate (κ d q t : ℕ) : Prop where
  free : 100*#(BRS.free κ d q t)*(2^q)^d ≤ 101*#(complete κ d t)
  test : 100*#(complete κ d t) ≤ 103*#(BRS.test κ d q t)*(2^q)^d
  jump : 99*#(complete κ d t) ≤ 200*#(below κ d t)

theorem accurate (κ d : ℕ) [NeZero d] [NeZero κ] :
    ∃ M : ℕ, 0 < M ∧ ∀ q t : ℕ, M ≤ t/2^q → Accurate κ d q t := by
  obtain ⟨M,hp,hm⟩ := absorb κ d
  refine ⟨M,hp,fun q t h => ?_⟩
  let m := t/2^q
  let N := #(complete κ d t)
  let G := (2^q)^d
  have he : 100*(extra κ d m * G) ≤ N := by rw [← mul_assoc]; exact hm q t h
  have hl : 100*(error κ d m * G) ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (extra_local _ _ _ (hp.trans_le h)))).trans he
  have hg : 100*(d*(loss κ m*(2*t+1)^(d-1))) ≤ N :=
    (Nat.mul_le_mul_left _ (extra_global κ d q t (hp.trans_le h))).trans he
  have hk : κ ≤ loss κ m := Nat.le_add_right _ _
  have hh : 100*(d*(κ*(2*t+1)^(d-1))) ≤ N :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk))).trans hg
  have hu : 100*(2*t+1)^(d-1) ≤ N := by
    apply le_trans _ hh
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (NeZero.pos κ)).trans
      (Nat.le_mul_of_pos_left _ (NeZero.pos d)))
  have hf : #(free κ d q t)*G ≤ #(test κ d q t)*G + error κ d m*G := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (free_upper _ _ _ _)
  have hb : #(test κ d q t)*G ≤ N := test_lower _ _ _ _
  have ha : N ≤ #(free κ d q t)*G + d*(κ*(2*t+1)^(d-1)) := global_upper _ _ _ _
  dsimp only [G] at hf hb ha hl
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc]
    omega
  · rw [mul_assoc]
    omega
  · have hj : N ≤ 2*#(below κ d t) + (2*t+1)^(d-1) := by
      obtain _|d := d
      · exact (NeZero.ne 0 rfl).elim
      · exact jump κ d t
    omega

namespace Order
variable (o : Order κ d) {n : ℕ}

theorem enough (M q n : ℕ) (hn : ((2*(M+1)+1)^d)*(2^q)^d < n) :
    0 < o.cutoff n ∧ M ≤ (o.cutoff n - 1)/2^q := by
  have hp : 0 < 2^q := Nat.pow_pos (by decide)
  have ht : (M+1)*2^q < o.cutoff n := by
    by_contra! h
    have hh : n ≤ (2*(o.cutoff n)+1)^d :=
      (o.count (Nat.zero_le _ |>.trans_lt hn)).2.trans (complete_bounds _ _ _).2
    rw [← mul_pow] at hn
    apply hn.not_ge
    apply hh.trans
    apply Nat.pow_le_pow_left
    rw [Nat.add_mul,one_mul,Nat.mul_assoc]
    omega
  refine ⟨by omega,(Nat.le_div_iff_mul_le hp).mpr ?_⟩
  rw [Nat.add_mul,one_mul] at ht
  omega

theorem cutoff_power [NeZero d] (hn : 0 < n) :
    (2 * o.cutoff n + 1)^d ≤ (4*d+1)^d * n := by
  let t := o.cutoff n
  let a := max (t/d) 1
  have hd := NeZero.pos d
  have ha : a^d ≤ n := by
    by_cases h : t/d = 0
    · simpa [a,h] using hn
    have ht := Nat.pos_of_ne_zero h
    have hl : d * (t/d-1) < t :=
      (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt ht Nat.one_pos) hd).trans_le (Nat.mul_div_le t d)
    have hm := Finset.card_le_card (BRS.tensor (κ := κ) hl)
    rw [card_box,Nat.sub_add_cancel ht] at hm
    rw [show a = t/d from max_eq_left ht]
    exact hm.trans (o.count hn).1.le
  have hh : t < d * (a+1) := by
    have h : t / d < a + 1 := by unfold a; omega
    exact (Nat.div_lt_iff_lt_mul hd).mp h |>.trans_eq (mul_comm _ _)
  have hp : 2*t+1 ≤ (4*d+1)*a := by
    have hu : 1 ≤ a := le_max_right _ _
    nlinarith
  exact (Nat.pow_le_pow_left hp d).trans
    ((mul_pow _ _ _).trans_le (Nat.mul_le_mul_left _ ha))

open Filter in
theorem cutoff_count (κ d : ℕ) [NeZero d] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ o : BRS.Order κ d,
      (#(o.plus n) : ℝ) ≤ (2+ε)*n ∧ (1/2-ε)*n ≤ (#(o.minus n) : ℝ) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (((4*d+1:ℕ):ℝ)^d/ε)
  filter_upwards [eventually_gt_atTop (((2*(K+1)+1)^d)*(2^0)^d)] with n hn
  intro o
  let t := o.cutoff n
  have hn' : 0 < n := (Nat.zero_le _).trans_lt hn
  have ht := (o.enough K 0 n hn).2
  simp only [pow_zero,Nat.div_one] at ht
  have hK' : K ≤ 2*t+1 := by unfold t; omega
  have hj : #(o.plus n) ≤ 2*#(o.minus n) + (2*t+1)^(d-1) := by
    obtain _|d := d
    · exact (NeZero.ne 0 rfl).elim
    exact jump κ d t
  have he : K * (2*t+1)^(d-1) ≤ (4*d+1)^d*n := by
    apply le_trans (Nat.mul_le_mul_right _ hK')
    rw [← pow_succ',Nat.sub_add_cancel (NeZero.pos d)]
    exact o.cutoff_power hn'
  have hr : (((2*t+1)^(d-1):ℕ):ℝ) ≤ ε*n := by
    have hc : (K:ℝ) * (((2*t+1)^(d-1):ℕ):ℝ) ≤ (((4*d+1:ℕ):ℝ)^d)*n := by exact_mod_cast he
    have hk := (div_lt_iff₀ hε).mp hK
    have hk' : 0 < (K:ℝ) := lt_trans (by positivity) hK
    exact le_of_mul_le_mul_left (hc.trans ((mul_le_mul_of_nonneg_right hk.le
      (Nat.cast_nonneg n)).trans_eq (mul_assoc _ _ _))) hk'
  have ha : (#(o.plus n):ℝ) ≤ 2*(#(o.minus n):ℝ) + (((2*t+1)^(d-1):ℕ):ℝ) := by
    exact_mod_cast hj
  have hb : (#(o.minus n):ℝ) < n := by exact_mod_cast (o.count hn').1
  have hc : (n:ℝ) ≤ #(o.plus n) := by exact_mod_cast (o.count hn').2
  constructor <;> linarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) n)]

def localFree (q n : ℕ) := free κ d q (o.cutoff n)
def localTest (q n : ℕ) := test κ d q (o.cutoff n-1)

theorem local_ratio (κ d : ℕ) [NeZero d] [NeZero κ] :
    ∃ K : ℕ, ∀ o : Order κ d, ∀ q n, K*(2^q)^d < n →
      10*#(o.localFree q n)*(2^q)^d ≤ 21*n ∧
      47*n ≤ 100*#(o.localTest q n)*(2^q)^d := by
  obtain ⟨M,_,hM⟩ := accurate κ d
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (cutoff_count κ d (ε := 1/100) (by norm_num))
  refine ⟨max ((2*(M+1)+1)^d) N,fun o q n hn => ?_⟩
  have h₁ : (2*(M+1)+1)^d * (2^q)^d < n :=
    (Nat.mul_le_mul_right _ (le_max_left _ _)).trans_lt hn
  have h₂ : N ≤ n := ((le_max_right _ _).trans
    (Nat.le_mul_of_pos_right _ (by positivity))).trans hn.le
  obtain ⟨hp,hm⟩ := o.enough M q n h₁
  have hc := hM q (o.cutoff n) (hm.trans (Nat.div_le_div_right (Nat.sub_le _ _)))
  have ht := (hM q _ hm).test
  have he : complete κ d (o.cutoff n-1) = below κ d (o.cutoff n) := by
    ext x
    rw [mem_complete,mem_below]
    omega
  rw [he] at ht
  obtain ⟨ha,hb⟩ := hN n h₂ o
  have hplus : 100*#(complete κ d (o.cutoff n)) ≤ 201*n := by
    have ht : 100*(#(o.plus n):ℝ) ≤ 201*n := by linarith
    exact_mod_cast ht
  have hminus : 49*n ≤ 100*#(below κ d (o.cutoff n)) := by
    have ht : 49*(n:ℝ) ≤ 100*(#(o.minus n):ℝ) := by linarith
    exact_mod_cast ht
  have hf := hc.free
  rw [mul_assoc] at hf
  rw [mul_assoc] at ht
  unfold localFree localTest
  rw [mul_assoc,mul_assoc 100]
  constructor <;> omega

end Order
end AHT.Common.BRS
