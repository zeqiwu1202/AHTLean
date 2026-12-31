import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Comparing powers up to arbitrarily small losses

Growth R p f means that f is eventually bounded in absolute value by
R raised to p+ε for every ε>0. The positive scale R tends to infinity.
This tracks all logarithms while preserving the strict exponent margins
in both parts of the canonical comparison.
-/

namespace AHT.Power
noncomputable section
open Real Filter Topology

structure Basis where
  b : ℝ
  pos : 0 < b

namespace Basis

def size (R : Basis) (n : ℕ) := (n:ℝ)^(1/R.b)

theorem large (R : Basis) : Tendsto R.size atTop atTop :=
  (tendsto_rpow_atTop (one_div_pos.mpr R.pos)).comp tendsto_natCast_atTop_atTop

theorem recover (R : Basis) (n : ℕ) : R.size n ^ R.b = n := by
  rw [size,← rpow_mul (Nat.cast_nonneg _),div_mul_cancel₀ _ R.pos.ne',rpow_one]

theorem one (R : Basis) : ∀ᶠ n in atTop, 1 ≤ R.size n :=
  R.large.eventually_ge_atTop 1

theorem power (R : Basis) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => R.size n ^ p) atTop atTop :=
  (tendsto_rpow_atTop hp).comp R.large

end Basis

def Growth (R : Basis) (p : ℝ) (f : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, |f n| ≤ R.size n ^ (p+ε)

namespace Growth

variable {R : Basis} {p q : ℝ} {f g : ℕ → ℝ}

theorem weaken (h : Growth R p f) (hp : p ≤ q) : Growth R q f := by
  intro ε hε
  filter_upwards [R.one,h ε hε] with n hn h'
  exact h'.trans (rpow_le_rpow_of_exponent_le hn (by linarith))

theorem mono (h : Growth R p f) (hle : ∀ᶠ n in atTop, |g n| ≤ |f n|) : Growth R p g := by
  intro ε hε
  filter_upwards [h ε hε, hle] with n hn ht
  exact ht.trans hn

theorem eq (h : Growth R p f) (he : ∀ᶠ n in atTop, g n = f n) : Growth R p g :=
  h.mono (he.mono fun _ h' => le_of_eq (congrArg abs h'))

theorem fixed (R : Basis) (a : ℝ) : Growth R 0 (fun _ => a) := by
  intro ε hε
  rw [zero_add]
  exact (R.power hε).eventually_ge_atTop |a|

theorem base (R : Basis) (p : ℝ) : Growth R p (fun n => R.size n ^ p) := by
  intro ε hε
  filter_upwards [R.one] with n hn
  rw [abs_of_nonneg (rpow_nonneg (zero_le_one.trans hn) _)]
  exact rpow_le_rpow_of_exponent_le hn (by linarith)

theorem sample (R : Basis) : Growth R R.b (fun n => n) :=
  (base R R.b).eq (.of_forall fun n => (R.recover n).symm)

theorem inv_sample (R : Basis) : Growth R (-R.b) (fun n => (n:ℝ)⁻¹) := by
  refine (base R (-R.b)).eq ?_
  filter_upwards [R.one] with n hn
  rw [rpow_neg (zero_le_one.trans hn),R.recover]

theorem mul (h : Growth R p f) (k : Growth R q g) : Growth R (p+q) (fun n => f n*g n) := by
  intro ε hε
  filter_upwards [R.one,h _ (half_pos hε),k _ (half_pos hε)] with n hn h' k'
  have hp := zero_lt_one.trans_le hn
  rw [abs_mul,show p+q+ε = (p+ε/2)+(q+ε/2) by ring,rpow_add hp]
  exact mul_le_mul h' k' (abs_nonneg _) (by positivity)

theorem scale (h : Growth R p f) (a : ℝ) : Growth R p (fun n => a*f n) :=
  ((fixed R a).mul h).weaken (zero_add _).le

theorem times (h : Growth R p f) (a : ℝ) : Growth R p (fun n => f n*a) :=
  (h.mul (fixed R a)).weaken (add_zero _).le

theorem divide (h : Growth R p f) (k : Growth R q (fun n => (g n)⁻¹)) :
    Growth R (p+q) (fun n => f n/g n) :=
  (h.mul k).eq (.of_forall fun _ => div_eq_mul_inv _ _)

theorem add (h : Growth R p f) (k : Growth R p g) : Growth R p (fun n => f n+g n) := by
  intro ε hε
  filter_upwards [R.one,h _ (half_pos hε),k _ (half_pos hε),
    (R.power (half_pos hε)).eventually_ge_atTop 2] with n hn h' k' ht
  have hp := zero_lt_one.trans_le hn
  rw [show p+ε = (p+ε/2)+ε/2 by ring,rpow_add hp]
  refine (abs_add_le _ _).trans ((add_le_add h' k').trans ?_)
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem sum (h : Growth R p f) (k : Growth R q g) {a : ℝ} (h₁ : p ≤ a) (h₂ : q ≤ a) :
    Growth R a (fun n => f n+g n) := (h.weaken h₁).add (k.weaken h₂)

theorem rpow (h : Growth R p f) {a : ℝ} (ha : 0 < a) :
    Growth R (p*a) (fun n => (f n)^a) := by
  intro ε hε
  filter_upwards [R.one,h _ (div_pos hε ha)] with n hn h'
  refine (abs_rpow_le_abs_rpow _ _).trans
    ((rpow_le_rpow (abs_nonneg _) h' ha.le).trans_eq ?_)
  rw [← rpow_mul (zero_le_one.trans hn),add_mul,div_mul_cancel₀ _ ha.ne']

theorem root (h : Growth R p f) : Growth R (p/2) (fun n => √(f n)) := by
  simp_rw [sqrt_eq_rpow]
  exact (h.rpow (by norm_num : (0:ℝ)<1/2)).weaken (by linarith)

theorem inv_root (h : Growth R p (fun n => (f n)⁻¹)) :
    Growth R (p/2) (fun n => (√(f n))⁻¹) := by
  simp_rw [← sqrt_inv]
  exact h.root

theorem sq (h : Growth R p f) : Growth R (p+p) (fun n => (f n)^2) :=
  (h.mul h).eq (.of_forall fun _ => pow_two _)

theorem absolute (h : Growth R p f) : Growth R p (fun n => |f n|) :=
  h.mono (.of_forall fun _ => (abs_abs _).le)

theorem log_of_ge (h : Growth R p f) (hf : ∀ᶠ n in atTop, 1 ≤ f n) :
    Growth R 0 (fun n => log (f n)) := by
  have hw : p ≤ |p| := le_abs_self _
  intro ε hε
  let e := ε / (2*(|p|+1))
  have he : 0 < e := by unfold e; positivity
  filter_upwards [h 1 zero_lt_one,R.one,hf,(R.power (half_pos hε)).eventually_ge_atTop (1/e)]
    with n hh hn hf' hh'
  have hp := zero_lt_one.trans_le hn
  rw [abs_of_nonneg (log_nonneg hf'),zero_add,show ε = ε/2+ε/2 by ring,rpow_add hp]
  rw [abs_of_pos (zero_lt_one.trans_le hf')] at hh
  refine (log_le_rpow_div (zero_le_one.trans hf') he).trans ?_
  rw [div_eq_mul_one_div]
  apply mul_le_mul _ hh' (by positivity) (by positivity)
  refine (rpow_le_rpow (zero_le_one.trans hf') hh he.le).trans ?_
  rw [← rpow_mul hp.le]
  apply rpow_le_rpow_of_exponent_le hn
  refine (mul_le_mul_of_nonneg_right (add_le_add_left hw 1) he.le).trans_eq ?_
  unfold e
  field_simp

theorem vanish (h : Growth R p f) (hp : p < 0) : Tendsto f atTop (𝓝 0) := by
  have hε : 0 < -p/2 := by linarith
  apply (tendsto_zero_iff_abs_tendsto_zero f).mpr
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) (h _ hε) ?_
  rw [show p + -p/2 = -(-p/2) by ring]
  exact (tendsto_rpow_neg_atTop hε).comp R.large

theorem eventually_le (h : Growth R p f) (k : Growth R q (fun n => (g n)⁻¹))
    (hp : p+q < 0) (hg : ∀ᶠ n in atTop, 0 < g n) : ∀ᶠ n in atTop, f n ≤ g n := by
  filter_upwards [((h.divide k).vanish hp).eventually_lt_const zero_lt_one,hg] with n hn hg'
  exact ((div_lt_one hg').mp hn).le

end Growth
end
end AHT.Power
