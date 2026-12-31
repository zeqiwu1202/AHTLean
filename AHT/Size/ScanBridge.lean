import AHT.Size.Normal
import AHT.RES.Localization

/-! # The chi-square reference grid from the actual deterministic RES crossings -/

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology
noncomputable section
namespace AHT.Size

/-- The two scalar distributional inputs, restricted to positive integer degrees
of freedom. The third input for size, Döbler, applies to the vector sample. -/
structure Tails (b : ℝ) : Prop where
  pos : 0 ≤ b
  upper : ∀ k : ℕ, 0 < k → ∀ x : ℝ, 0 < x →
    (GammaLaw.law √(k : ℝ)).real {z | 2 * √(k * x) + 2 * x < z - k} ≤ exp (-x)
  lower : ∀ k : ℕ, 0 < k →
    (GammaLaw.law √(k : ℝ)).real (Iic (k - 2 * √(k : ℝ))) ≤ exp (-1)
  berry : ∀ k : ℕ, 0 < k → ∀ t : ℝ,
    |(GammaLaw.law √(k : ℝ)).real {x | (x - k) / √(k : ℝ) ≤ t} -
      (gaussianReal 0 1).real (Iic (t / √2))| ≤ b / √(k : ℝ)

namespace Scan

open RES

variable {ι : Type*} (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) {b : ℝ}

theorem root_pos (n i : ℕ) : 0 < √(S.J n i : ℝ) :=
  sqrt_pos.mpr (by exact_mod_cast S.Jpos n i)

def grid (a : ι) : Grid where
  plus := fun n => S.plus n a
  minus := fun n => S.minus m n a
  law := fun n i => GammaLaw.canonical (root_pos S n i)

def reference : Grid := along (grid S m) p

theorem root (n i : ℕ) : ((reference S m p).law n i).s = √(S.J n i : ℝ) := rfl

theorem rank (n i : ℕ) : ((reference S m p).law n i).s ^ 2 = (S.J n i : ℝ) := by
  rw [root, sq_sqrt (Nat.cast_nonneg _)]

theorem dyadic (n i : ℕ) :
    ((reference S m p).law n i).s ^ 2 = ((reference S m p).law n 0).s ^ 2 * 2 ^ i := by
  rw [rank, rank, S.Jreal, S.Jreal, pow_zero, mul_one]

theorem dimensions :
    ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n,
      ((reference S m p).law n i).s ^ 2 = ((reference S m p).law n 0).s ^ 2 * 2 ^ i ∧
      ((reference S m p).law n i).s ^ 2 ≤ n := by
  filter_upwards [S.found] with n hn
  intro i hi
  refine ⟨dyadic S m p n i, ?_⟩
  rw [rank]
  exact_mod_cast ((S.more n i).trans ((hn (p n)).fits i (Grid.mem_slots.mp hi))).le

theorem growth (tail : Tails b) : (reference S m p).Growth := by
  refine ⟨S.plus_top p, ⟨1 / log 2, div_pos one_pos (log_pos (by norm_num)), ?_⟩,
    ⟨prefactor S.d S.e / 4, div_pos (prefactor_pos ..) (by norm_num), ?_⟩, ?_⟩
  · filter_upwards [S.order] with n hn using (hn (p n)).2.2
  · filter_upwards [start_order S.hd S.e] with n hn
    intro i _
    rw [rank]
    exact hn.1.trans (Nat.cast_le.mpr (S.Jmin n i))
  · exact Eventually.of_forall fun n i _ => GammaLaw.laurent_massart (root_pos S n i)
      (by rw [sq_sqrt (Nat.cast_nonneg _)]; exact tail.upper _ (S.Jpos n i))
      (by rw [sq_sqrt (Nat.cast_nonneg _)]; exact tail.lower _ (S.Jpos n i))

theorem buffer : (reference S m p).Buffer :=
  ⟨(S.minus_order m).mono fun n h => (h (p n)).2, S.ratio_one m p⟩

theorem normal (tail : Tails b) (n i : ℕ) (t : ℝ) :
    |Marginal.standardNormal.cdf (t / √2) - (1 - ((reference S m p).law n i).tail t)| ≤
      b / ((reference S m p).law n i).s :=
  Marginal.chi_normal (root_pos S n i)
    (by rw [sq_sqrt (Nat.cast_nonneg _)]; exact tail.berry _ (S.Jpos n i)) t

/-- The operator error d is a constant times amplified. -/
theorem window_eq (n i : ℕ) :
    log (log (n : ℝ)) * √(S.J n i : ℝ) * S.amplified n i =
      window S.a n (S.J n i) := by
  unfold RES.Scan.amplified RES.Scan.noise window
  rw [mul_div_assoc, sqrt_mul (Nat.cast_nonneg _)]
  calc
    _ = log (log (n : ℝ)) * (√(S.J n i : ℝ))^2 * (S.J n i : ℝ)^S.a *
        √(log (S.J n i : ℝ) / n) := by ring
    _ = _ := by rw [sq_sqrt (Nat.cast_nonneg _)]

/-- It suffices to use geometric ratio 1/2 for every nonnegative degree of
ill-posedness, including the endpoint a = 0. -/
theorem cost_scale :
    ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n,
      ((reference S m p).law n i).s * S.amplified n i ≤
        S.cap / log (log (n : ℝ)) * (1 / 2 : ℝ) ^ ((reference S m p).plus n - i) := by
  filter_upwards [S.uniform_cap, ll_top.eventually (eventually_gt_atTop 0)] with n hn hl
  intro i hi
  have h : i ≤ S.plus n (p n) := Grid.mem_slots.mp hi
  let l := S.plus n (p n) - i
  have he : (2 : ℝ)^l * S.J n i ≤ S.J n (S.plus n (p n)) := by
    rw [← S.Jshift, Nat.add_sub_of_le h]
  have hx : 1 ≤ (S.J n i : ℝ) := by exact_mod_cast S.Jpos n i
  have hw := (window_scale S.ha hl.le hx (one_le_pow₀ (by norm_num)) he).trans
    (hn (p n) _ le_rfl)
  rw [← window_eq] at hw
  change _ ≤ _ * (1 / 2 : ℝ) ^ l
  rw [root, one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    le_div_iff₀ hl]
  exact (le_of_eq (by ring)).trans hw

theorem size_scale :
    ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n,
      ((reference S m p).law n i).s ^ 2 / √(n : ℝ) ≤ S.cap / log (log (n : ℝ)) := by
  filter_upwards [S.uniform_cap, ll_top.eventually (eventually_gt_atTop 0),
    (start_top S.hd S.e).eventually (eventually_ge_atTop (exp 1))] with n hn hl he
  intro i hi
  have h : i ≤ S.plus n (p n) := Grid.mem_slots.mp hi
  have hx : 1 ≤ (S.J n i : ℝ) := by exact_mod_cast S.Jpos n i
  have hj : 1 ≤ log (S.J n i : ℝ) := by
    rw [← exp_le_exp, exp_log (by linarith : 0 < (S.J n i : ℝ))]
    exact he.trans (Nat.cast_le.mpr (S.Jmin n i))
  rw [rank, le_div_iff₀ hl]
  refine le_trans ?_ (hn (p n) i h)
  unfold window
  rw [sqrt_div (by linarith)]
  calc
    _ = log (log (n : ℝ)) * S.J n i * 1 * (1 / √(n : ℝ)) := by ring
    _ ≤ _ := by
      have hs := one_le_rpow hx S.ha
      have ht := Real.one_le_sqrt.mpr hj
      gcongr

end Scan
end AHT.Size
