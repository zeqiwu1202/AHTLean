import AHT.Size.ThresholdTail

/-! # From the B.7 exponential bounds to a common good event over the RES grid -/

open MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace AHT.Size.Scan
open Coupling Threshold

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {m : ℕ} {p : ℕ → ι} {R : ∀ n, Row H X W Z n} {B C w₀ L q A F : ℝ}
  {T : ℕ → ℕ → Set H} {T₀ : Set H}

theorem size_constant (S : RES.Scan ι) : 1 ≤ S.D := by
  have hp : 0 < (S.J 1 1 : ℝ) := by exact_mod_cast S.Jpos 1 1
  have hk : (S.J 1 1 : ℝ) ≤ S.k 1 1 := by exact_mod_cast (S.more 1 1).le
  exact le_of_mul_le_mul_right ((one_mul _).le.trans (hk.trans (S.few _ _))) hp

theorem dimension (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) :
    ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n,
      ((reference S m p).law n i).s ^ 2 ≤ √(n : ℝ) := by
  filter_upwards [size_scale S m p, logLogN.eventually (eventually_gt_atTop S.cap),
    eventually_gt_atTop 0] with n hs hl hn
  intro i hi
  exact (div_le_one (by positivity : 0 < √(n:ℝ))).mp
    ((hs i hi).trans ((div_le_one (S.cap_pos.trans hl)).mpr hl.le))

def failures (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) (R : ∀ n, Row H X W Z n)
    (T : ℕ → ℕ → Set H) (A : ℝ) (n : ℕ) :=
  ⋃ i ∈ (reference S m p).slots n, exceptional (R n) (reference S m p) i (T n i) S.D A

/-- Uniform inputs to B.7 at all slots of the array, for a fixed entropy
class. No probability inequalities for the empirical process are assumed. -/
structure Sieve (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) (R : ∀ n, Row H X W Z n)
    (T : ℕ → ℕ → Set H) (T₀ : Set H) (q F : ℝ) : Prop where
  qlo : 0 ≤ q
  qhi : q ≤ 4/3
  density : ∀ᶠ n in atTop, Nonempty ((R n).D.ConditionalDensity (R n).P F)
  subset : ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n, T n i ⊆ T₀
  measurable : ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n,
    Power.PointwiseMeasurable ((R n).D.score '' T n i)
  comp : ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n, (R n).hₙ ∈ T n i
  fit : ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n, ∀ ω, ((R n).slot i).fit ω ∈ T n i

theorem failures_bound (h : Array S m p R B C w₀ L) (s : Sieve S m p R T T₀ q F)
    (ha : 0 ≤ A) (ht : ∀ᶠ n in atTop, Empirical.thresholdResult (R n).D T₀ q F (√B+B) A) :
    ∀ᶠ n in atTop, (extension (R n).P n).real (failures S m p R T A n) ≤
      2 * 2 / ((reference S m p).law n 0).s^2 := by
  filter_upwards [h.valid, h.dim, s.density, s.subset, s.measurable, ht, S.found,
    dimension S m p, budget, eventually_ge_atTop 1] with n hv hd hf hu hm ht' hK hj hr hn
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum ?_).trans
    (Comparison.inverse_squares (G := reference S m p) (by norm_num : (0 : ℝ) ≤ 2)
      (fun i _ => dyadic S m p n i)))
  intro i hi
  have hs : 1 ≤ ((reference S m p).law n i).s := by
    rw [root, Real.one_le_sqrt]
    exact_mod_cast S.Jpos n i
  have hs' := (zero_lt_one.trans_le hs)
  have hk : ((R n).slot i).K = S.k n i := (hd i hi).1
  refine (tail_both (hv i hi) hr hn (size_constant S) ha s.qlo s.qhi ht' (Classical.choice hf)
    (hu i hi) (hm i hi) hs (hj i hi) ?_ ?_ ?_).trans ?_
  · rw [hk, rank]
    exact_mod_cast (S.more n i).le
  · rw [hk]
    exact_mod_cast ((hK (p n)).fits i (Grid.mem_slots.mp hi)).le
  · rw [hk, rank]
    exact S.few n i
  · rw [exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hs' _)
      (by linarith [add_one_le_exp (((reference S m p).law n i).s ^ 2)])

theorem failures_small (h : Array S m p R B C w₀ L) (s : Sieve S m p R T T₀ q F)
    (ha : 0 ≤ A) (ht : ∀ᶠ n in atTop, Empirical.thresholdResult (R n).D T₀ q F (√B+B) A) :
    Tendsto (fun n => (extension (R n).P n).real (failures S m p R T A n)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => ((reference S m p).law n 0).s ^ 2) atTop atTop := by
    simp_rw [rank, RES.Scan.J, pow_zero, mul_one]
    exact RES.start_top S.hd S.e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2:ℝ)*2)).div_atTop hd)
    (Eventually.of_forall fun _ => measureReal_nonneg) (failures_bound h s ha ht)

def enlarge (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) (R : ∀ n, Row H X W Z n)
    (T : ℕ → ℕ → Set H) (A : ℝ) (n : ℕ) :=
  { R n with exceptional := (R n).exceptional ∪ failures S m p R T A n }

theorem enlarged (h : Array S m p R B C w₀ L)
    (he : Tendsto (fun n => (extension (R n).P n).real (failures S m p R T A n)) atTop (𝓝 0)) :
    Array S m p (enlarge S m p R T A) B C w₀ L := by
  refine ⟨h.adequate, h.positive, h.envelope, h.comparator, h.constant, h.weight, ?_,
    h.dim, ?_, ?_, ?_⟩
  · filter_upwards [h.valid] with n hn
    intro i hi
    have a := hn i hi
    exact ⟨a.rank, a.rows, a.basis, a.bounded, a.envelope, a.approx,
      fun ω hω => a.fit ω (fun he => hω (Or.inl he)), a.d⟩
  · filter_upwards [h.cutoff] with n hn
    exact fun ω hω => hn ω (fun hx => hω (Or.inl hx))
  · filter_upwards [h.aligned] with n hn
    exact fun i hi ω hω => hn i hi ω (fun hx => hω (Or.inl hx))
  · have ht := h.bad.add he
    rw [add_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => measureReal_nonneg) (fun _ => measureReal_union_le _ _)

end AHT.Size.Scan
