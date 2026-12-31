import AHT.Core.AdaptiveRate
import AHT.RES.Localization

/-! The deterministic pair of Lemma B.13 and its location in the random grid. -/
noncomputable section
open Filter Real
namespace AHT.RES.Scan
variable {P : Type*} (S : Scan P) (s : Smoothness)

def qualifies (n i : ℕ) := i ≤ S.bar n ∧ s.target n ≤ (S.J n i : ℝ)

open Classical in
def chosen (n : ℕ) := if h : ∃ i, S.qualifies s n i then Nat.find h else S.bar n

def dimension (n : ℕ) := S.J n (S.chosen s n)

theorem margin (hw : 3/4 + S.a < s.w) : s.exponent * S.β < 1 := by
  have := s.wpos
  unfold Smoothness.exponent β
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

/-- Uniform power sandwich for J⁺ = n^(1/β + o(1)). -/
theorem crossing_exponent {ε A : ℝ} (he : 0 < ε) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ p,
      A * (n:ℝ)^(1/S.β-ε) ≤ S.J n (S.plus n p) ∧
      (S.J n (S.plus n p):ℝ) ≤ (n:ℝ)^(1/S.β+ε) := by
  have hb := S.βpos
  have hl : (1/S.β-ε)*S.β < 1 := by
    rw [sub_mul, one_div_mul_cancel hb.ne']
    exact sub_lt_self _ (by positivity)
  have hs := (tendsto_rpow_atTop (show 0 < ε*S.β by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [S.above_power hl hA, S.uniform_cap, ll_top.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp (start_top S.hd S.e)).eventually_ge_atTop 1,
    hs.eventually_ge_atTop (S.cap^2), eventually_gt_atTop 0] with n h hc hll hlog hn h0
  intro p
  refine ⟨h p,?_⟩
  let x := (S.J n (S.plus n p):ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast S.Jpos n (S.plus n p)
  change 1 ≤ log (start S.d S.e n : ℝ) at hlog
  have hx' : 1 ≤ log x := hlog.trans (log_le_log
    (by exact_mod_cast start_pos S.d S.e n) (by unfold x; exact_mod_cast S.Jmin n (S.plus n p)))
  have hw : 0 ≤ window S.a n x := by
    have := zero_le_one.trans hll
    unfold window; positivity
  have hu := pow_le_pow_left₀ hw (hc p _ le_rfl) 2
  rw [window_sq _ _ hx, div_le_iff₀ (by positivity)] at hu
  have hn' : 0 < (n:ℝ) := by positivity
  apply (rpow_le_rpow_iff (by positivity) (by positivity) hb).mp
  rw [← rpow_mul hn'.le, add_mul, one_div_mul_cancel hb.ne', rpow_add hn', rpow_one]
  change x ^ S.β ≤ _
  have hx0 := zero_lt_one.trans_le hx
  calc
    _ ≤ log (log n)^2 * x^S.β * log x := by
      exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hll)).trans
        (le_mul_of_one_le_right (by positivity) hx')
    _ ≤ S.cap^2 * n := hu
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hn hn'.le

theorem start_le_target : ∀ᶠ n in atTop, (start S.d S.e n : ℝ) ≤ s.target n := by
  have hw := s.wpos
  filter_upwards [start_order S.hd S.e,s.target_bounds,
    log_power_small (prefactor S.d S.e) (1/2) (by positivity : 0 < 1/(8*s.w))]
    with n ho ht hl
  rw [← sqrt_eq_rpow] at hl
  exact ho.2.trans (hl.trans ht.1)

structure Selection (b n : ℕ) : Prop where
  first : S.qualifies s n (S.chosen s n)
  minimal : ∀ j < S.chosen s n, (S.J n j : ℝ) < s.target n
  upper : (S.dimension s n : ℝ) < 2*s.target n
  lower_grid : ∀ p, S.chosen s n < S.minus b n p

theorem selection_of_law (b : ℕ) (hw : 3/4 + S.a < s.w) :
    ∀ᶠ n in atTop, S.Selection s b n := by
  classical
  have hroot : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : s.exponent ≤ 1/2 := by
    have := s.wpos
    rw [Smoothness.exponent, div_le_iff₀ (by positivity)]
    linarith [s.hw]
  have hgap : 0 < 1/S.β-s.exponent :=
    sub_pos.mpr ((lt_div_iff₀ S.βpos).mpr (S.margin s hw))
  have hplus := S.crossing_exponent hgap (by positivity : 0 < (2:ℝ)^b * 2)
  rw [sub_sub_cancel] at hplus
  filter_upwards [S.start_le_target s, s.target_bounds, S.minus_order b,
    hroot.eventually (eventually_gt_atTop (2*S.D)),eventually_gt_atTop 0,
    hplus] with n h ht hm hr hn hp
  obtain ⟨i,hi,hu,hj⟩ := S.dyadic h
  have hgrid (p : P) : i < S.minus b n p := by
    have hk : (S.J n (i+b) : ℝ) < S.J n (S.plus n p) := by
      rw [Jshift]
      refine lt_of_lt_of_le ?_ (hp p).1
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left (hu.trans_le (mul_le_mul_of_nonneg_left ht.2
        (by norm_num))) (by positivity)
    have hi' := (S.Jmono n).lt_iff_lt.mp (Nat.cast_lt.mp hk)
    have := (hm p).1
    omega
  have hT : s.target n ≤ √(n:ℝ) := by
    rw [sqrt_eq_rpow]
    exact ht.2.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp)
  have hfit : (S.k n i : ℝ) < n := calc
    _ ≤ S.D * S.J n i := S.few ..
    _ < S.D * (2*√(n:ℝ)) := mul_lt_mul_of_pos_left (by linarith) S.hD
    _ = 2*S.D*√(n:ℝ) := by ring
    _ < √(n:ℝ)*√(n:ℝ) := mul_lt_mul_of_pos_right hr (by positivity)
    _ = _ := Real.mul_self_sqrt (by positivity)
  have hb := S.below_bar (show S.k n i < n by exact_mod_cast hfit)
  have hqi : S.qualifies s n i := ⟨hb,hi⟩
  have hex : ∃ j, S.qualifies s n j := ⟨i,hqi⟩
  have he : S.chosen s n = i := by
    rw [chosen, dif_pos hex]
    exact le_antisymm (Nat.find_min' hex hqi) (le_of_not_gt fun hh =>
      (hj _ hh).not_ge (Nat.find_spec hex).2)
  constructor
  · rwa [he]
  · rwa [he]
  · rwa [dimension,he]
  · rwa [he]

theorem dimension_bounds (hw : 3/4 + S.a < s.w) :
    ∀ᶠ n in atTop, s.δ n ^ (-(1/s.w)) ≤ S.dimension s n ∧
      (S.dimension s n : ℝ) < 2*s.δ n ^ (-(1/s.w)) := by
  filter_upwards [S.selection_of_law s 1 hw] with n h using ⟨h.first.2,h.upper⟩

theorem Selection.selected {S : Scan P} {s : Smoothness} {b n : ℕ} {p : P} {f : ℕ → ℝ}
    (h : S.Selection s b n) (hcut : S.Localized b n p f) :
    S.chosen s n ∈ S.slots n f ∧ (S.slots n f).card ≤ S.plus n p := by
  rw [hcut.grid, Finset.card_range, Finset.mem_range]
  exact ⟨(h.lower_grid p).trans_le hcut.lo, hcut.hi⟩

end AHT.RES.Scan
