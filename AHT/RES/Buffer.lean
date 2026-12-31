import AHT.RES.Endpoint

/-! A single fixed buffer for the lower grid, independent of n and the law. -/
noncomputable section
open Filter Real
open scoped Topology
namespace AHT.RES.Scan
variable {P : Type*} (S : Scan P)

/-- Scaling a dimension by u multiplies the power factor by u^(1+a). -/
theorem window_power {x y u a : ℝ} {n : ℕ} (ha : 0 ≤ a)
    (hl : 0 ≤ log (log (n : ℝ))) (hx : 1 ≤ x) (hu : 1 ≤ u) (hy : u*x ≤ y) :
    u^(1+a) * window a n x ≤ window a n y := by
  have hx0 := zero_lt_one.trans_le hx
  have hu0 := zero_lt_one.trans_le hu
  have hxy := (le_mul_of_one_le_left hx0.le hu).trans hy
  have hy0 := hx0.trans_le hxy
  calc
    _ = log (log (n : ℝ)) * (u*x) * (u*x)^a * √(log x / n) := by
      rw [window, mul_rpow hu0.le hx0.le, rpow_add hu0, rpow_one]
      ring
    _ ≤ _ := by unfold window; gcongr

def Adequate (b : ℕ) : Prop :=
  1 ≤ b ∧ S.hi * S.cap ≤ ((2:ℝ)^b)^(1+S.a) * (1 - S.ρ)

theorem exists_buffer : ∃ b, S.Adequate b := by
  have hp := sub_pos.mpr S.ρ_lt
  have ha : 0 < 1+S.a := by linarith [S.ha]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (S.hi*S.cap / (1-S.ρ))
    (one_lt_rpow (by norm_num : (1:ℝ)<2) ha)
  refine ⟨m+1, by omega, (div_le_iff₀ hp).mp ?_⟩
  rw [← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm _ (1+S.a), rpow_mul_natCast (by norm_num)]
  exact hm.le.trans (pow_le_pow_right₀ (one_lt_rpow (by norm_num) ha).le (by omega))

theorem minus_order (b : ℕ) :
    ∀ᶠ n in atTop, ∀ p, S.minus b n p + b = S.plus n p ∧ S.minus b n p ≤ S.plus n p := by
  filter_upwards [S.large_nat (b+1)] with n hn
  intro p
  have := hn p
  unfold minus
  omega

theorem close (b : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, |(S.plus n p : ℝ) / S.minus b n p - 1| < ε := by
  filter_upwards [S.minus_order b, S.large ((b : ℝ)/ε + b + 1)] with n hn hl
  intro p
  have he : (S.minus b n p : ℝ) + b = S.plus n p := by exact_mod_cast (hn p).1
  have hm : 0 < (S.minus b n p : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _ : 1 ≤ S.minus b n p))
  have hb : (b : ℝ) / ε < S.minus b n p := by linarith [hl p]
  rw [← he, add_div, div_self hm.ne', add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀' hm).mpr ((div_lt_iff₀ hε).mp hb)

theorem ratio_one (b : ℕ) (p : ℕ → P) :
    Tendsto (fun n => (S.plus n (p n) : ℝ) / S.minus b n (p n)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [S.close b ε hε] with n h
  rw [Real.dist_eq]
  exact h (p n)

variable {S}

theorem Adequate.below {b : ℕ} (hb : S.Adequate b) :
    ∀ᶠ n in atTop, ∀ p, ∀ i < S.minus b n p, S.ratio n p i ≤ 1-S.ρ := by
  have hp := S.hi_pos
  filter_upwards [S.uniform_cap, S.minus_order b,
    (start_top S.hd S.e).eventually (eventually_ge_atTop S.D),
    ll_top.eventually (eventually_ge_atTop 0)] with n hc hm hd hl
  intro p i hi
  have hidx : i + b ≤ S.plus n p := by have := (hm p).1; omega
  have hk : (2:ℝ)^b * S.J n i ≤ S.J n (S.plus n p) := by
    rw [← Jshift]; exact_mod_cast (S.Jmono n).monotone hidx
  let r := ((2:ℝ)^b)^(1+S.a)
  have hr : 0 < r := by unfold r; positivity
  have hw := (window_power S.ha hl (by exact_mod_cast S.Jpos n i)
    (one_le_pow₀ (by norm_num)) hk).trans (hc p _ le_rfl)
  apply le_of_mul_le_mul_left _ hr
  calc
    _ ≤ r * (S.hi * window S.a n (S.J n i)) :=
      mul_le_mul_of_nonneg_left (S.compare p i hl hd).2 hr.le
    _ = S.hi * (r * window S.a n (S.J n i)) := mul_left_comm ..
    _ ≤ S.hi * S.cap := mul_le_mul_of_nonneg_left hw hp.le
    _ ≤ _ := hb.2

/-- Lemma B.2. The pointwise bound over the finite range is equivalent to
the maximum bound because the lower grid always contains its zeroth slot. -/
theorem deterministic_res_buffer (S : Scan P) :
    ∃ b : ℕ, 1 ≤ b ∧
      (∀ᶠ n in atTop, ∀ p, ∀ i < S.minus b n p, S.ratio n p i ≤ 1-S.ρ) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p,
        |(S.plus n p : ℝ) / S.minus b n p - 1| < ε := by
  obtain ⟨b,hb⟩ := S.exists_buffer
  exact ⟨b,hb.1,hb.below,S.close b⟩

end AHT.RES.Scan
