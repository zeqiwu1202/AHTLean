import AHT.RES.Crossing

/-! Lemma B.1. All eventual bounds hold simultaneously for all laws. -/
noncomputable section
open Filter Real
open scoped Topology
namespace AHT.RES.Scan
variable {P : Type*} (S : Scan P)

def slope := 1 / (4*S.β)

theorem slope_pos : 0 < S.slope := div_pos one_pos (mul_pos (by norm_num) S.βpos)

theorem order : ∀ᶠ n : ℕ in atTop, ∀ p,
    2*S.slope * log (n : ℝ) ≤ log (S.J n (S.plus n p) : ℝ) ∧
    S.slope / log 2 * log (n : ℝ) ≤ S.plus n p ∧
    (S.plus n p : ℝ) ≤ 1 / log 2 * log (n : ℝ) := by
  have hβ := S.βpos
  have hr : 2*S.slope*S.β < 1 := by unfold slope; field_simp; norm_num
  have h2 : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [S.above_power hr one_pos, start_small S.hd S.e S.slope_pos,
    S.found, eventually_gt_atTop 0] with n hp hs hf hn
  intro p
  have he := hp p
  rw [one_mul] at he
  have hl := log_le_log (by positivity) he
  rw [log_rpow (by positivity)] at hl
  have hj : (S.J n (S.plus n p) : ℝ) < n := by
    exact_mod_cast (S.more ..).trans ((hf p).fits _ le_rfl)
  have hj0 : 0 < (S.J n (S.plus n p) : ℝ) := by exact_mod_cast S.Jpos ..
  have hu := log_le_log hj0 hj.le
  have hb := log_nonneg (show 1 ≤ (start S.d S.e n : ℝ) by exact_mod_cast start_pos ..)
  refine ⟨hl, ?_⟩
  rw [logJ] at hl hu
  rw [div_mul_eq_mul_div, div_le_iff₀ h2, div_mul_eq_mul_div, le_div_iff₀ h2]
  constructor <;> linarith

theorem large (r : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ p, r ≤ (S.plus n p : ℝ) := by
  have h := log_top.const_mul_atTop (div_pos S.slope_pos (log_pos (by norm_num : (1:ℝ) < 2)))
  filter_upwards [h.eventually (eventually_ge_atTop r), S.order] with n hn ho
  exact fun p => hn.trans (ho p).2.1

theorem large_nat (m : ℕ) : ∀ᶠ n in atTop, ∀ p, m ≤ S.plus n p := by
  filter_upwards [S.large m] with n h
  exact fun p => by exact_mod_cast h p

theorem plus_top (p : ℕ → P) :
    Tendsto (fun n => (S.plus n (p n) : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [S.large r] with n hn using hn (p n)

theorem uniform_cap : ∀ᶠ n : ℕ in atTop, ∀ p, ∀ i ≤ S.plus n p,
    window S.a n (S.J n i) ≤ S.cap := by
  have hh := S.lo_pos
  filter_upwards [S.large_nat 1, S.found,
    (start_top S.hd S.e).eventually (eventually_ge_atTop S.D),
    (start_top S.hd S.e).eventually (eventually_ge_atTop 2),
    ll_top.eventually (eventually_ge_atTop 0)] with n h1 hf hd hb hl
  intro p i hi
  let j := S.plus n p - 1
  have hj : j + 1 = S.plus n p := Nat.sub_add_cancel (h1 p)
  have hx : 2 ≤ (S.J n j : ℝ) := hb.trans (Nat.cast_le.mpr (S.Jmin n j))
  have hw := (S.compare p j hl hd).1.trans ((hf p).before j (by omega)).le
  have he : window S.a n (S.J n j) ≤ (1+S.ρ)/S.lo := (le_div_iff₀' hh).mpr hw
  have hm : (1:ℝ) * S.J n i ≤ S.J n (j+1) := by
    rw [one_mul, hj]; exact_mod_cast (S.Jmono n).monotone hi
  have hw' := window_scale S.ha hl (by exact_mod_cast S.Jpos n i) le_rfl hm
  rw [one_mul, Jnext] at hw'
  exact hw'.trans ((window_double hl hx).trans (mul_le_mul_of_nonneg_left he (by positivity)))

def endpoint (n : ℕ) (p : P) :=
  (S.J n (S.plus n p) : ℝ)^S.β * log (n : ℝ) * log (log (n : ℝ)) / n

theorem endpoint_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, S.endpoint n p ≤ ε := by
  have hs := S.slope_pos
  filter_upwards [S.uniform_cap, S.order, ll_top.eventually
    (eventually_ge_atTop (S.cap^2 / (2*S.slope*ε))),
    ll_top.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with n hc ho ht hl hn
  intro p
  let x := (S.J n (S.plus n p) : ℝ)
  let L := log (log (n : ℝ))
  have hx : 1 ≤ x := by unfold x; exact_mod_cast S.Jpos n (S.plus n p)
  have hx' : 0 < x := by linarith
  have hp : 0 ≤ window S.a n x := by unfold window; positivity
  have hw := pow_le_pow_left₀ hp (hc p _ le_rfl) 2
  rw [window_sq _ _ hx] at hw
  have ht' := (div_le_iff₀ (by positivity)).mp ht
  have hL : 0 < L := hl
  apply le_of_mul_le_mul_left _ (show 0 < L*(2*S.slope) by positivity)
  calc
    _ = L^2 * x^S.β * (2*S.slope * log (n : ℝ)) / n := by unfold endpoint x L; ring
    _ ≤ L^2 * x^S.β * log x / n := by
      have he := (ho p).1
      gcongr
    _ ≤ S.cap^2 := hw
    _ ≤ _ := ht'.trans_eq (by unfold L; ring)

/-- Deterministic crossing index, dimension, and little-o bound (B.1). -/
theorem deterministic_res_crossing_endpoint :
    (∀ᶠ n in atTop, ∀ p, (∃ i, S.cross n p i) ∧ S.J n (S.plus n p) < n) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p,
      c * log (n : ℝ) ≤ S.plus n p ∧ (S.plus n p : ℝ) ≤ C * log (n : ℝ)) ∧
    (∀ r : ℝ, ∀ᶠ n in atTop, ∀ p, r ≤ (S.plus n p : ℝ)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p, |S.endpoint n p| ≤ ε := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨?_, ⟨_,_,div_pos S.slope_pos h2,div_pos one_pos h2,?_⟩, S.large, ?_⟩
  · filter_upwards [S.found] with n hn
    exact fun p => ⟨⟨_,(hn p).hit⟩,(S.more ..).trans ((hn p).fits _ le_rfl)⟩
  · filter_upwards [S.order] with n hn using fun p => (hn p).2
  · intro ε hε
    filter_upwards [S.endpoint_small ε hε, log_top.eventually (eventually_ge_atTop 0),
      ll_top.eventually (eventually_ge_atTop 0)] with n h hl hll
    intro p
    rw [abs_of_nonneg (show 0 ≤ S.endpoint n p by unfold endpoint; positivity)]
    exact h p

end AHT.RES.Scan
