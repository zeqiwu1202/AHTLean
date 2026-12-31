import AHT.RES.Window

/-! A uniform witness to the crossing, valid even for nonmonotone K. -/
noncomputable section
open Filter Real
namespace AHT.RES

theorem window_root {x a : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : 0 < n)
    (hl : 0 ≤ log (log (n : ℝ))) (hx : √(n : ℝ) ≤ x) (hr : 1 ≤ log x) :
    log (log (n : ℝ)) ≤ window a n x := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx1 := (Real.one_le_sqrt.mpr hn').trans hx
  have hp := one_le_rpow hx1 ha
  have ht : 1 / √(n : ℝ) ≤ √(log x / (n : ℝ)) := by
    rw [sqrt_div (by linarith)]
    exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr hr) (by positivity)
  calc
    _ = log (log (n : ℝ)) * √(n : ℝ) * 1 * (1 / √(n : ℝ)) := by
      field_simp
    _ ≤ _ := by unfold window; gcongr

namespace Scan
variable {P : Type*} (S : Scan P)

def β := 2*S.a+2

theorem βpos : 0 < S.β := by unfold β; linarith [S.ha]

structure Found (n : ℕ) (p : P) : Prop where
  hit : S.cross n p (S.plus n p)
  before : ∀ i < S.plus n p, S.ratio n p i < 1+S.ρ
  fits : ∀ i ≤ S.plus n p, S.k n i < n
  big : 1 ≤ S.hi * window S.a n (S.J n (S.plus n p))

/-- B.1: J at the last admissible pair has order n. Its ratio diverges
uniformly in the law, so the fallback is unnecessary. -/
theorem endpoint_diverges (M : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ p, M ≤ S.ratio n p (S.bar n) := by
  have hp := S.lo_pos
  have hd := S.hD
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [start_order S.hd S.e,
    log_power_small (prefactor S.d S.e) (1/2) (by norm_num : (0:ℝ) < 1/2),
    hs.eventually (eventually_gt_atTop (2*S.D)),
    (tendsto_log_atTop.comp hs).eventually (eventually_ge_atTop 1),
    (start_top S.hd S.e).eventually (eventually_ge_atTop S.D),
    ll_top.eventually (eventually_ge_atTop 0),
    ll_top.eventually (eventually_ge_atTop (M / S.lo)),
    eventually_gt_atTop 0] with n ho ht hs1 hs2 hd' hl hr hn
  rw [← sqrt_eq_rpow, ← sqrt_eq_rpow] at ht
  obtain ⟨i,hi,hu,_⟩ := S.dyadic (ho.2.trans ht)
  have hfit : ∀ j ≤ i, S.k n j < n := by
    intro j hj
    have hj' : (S.J n j : ℝ) ≤ S.J n i := by exact_mod_cast (S.Jmono n).monotone hj
    have : (S.k n j : ℝ) < n := calc
      _ ≤ S.D * S.J n j := S.few ..
      _ < S.D * (2 * √(n : ℝ)) := mul_lt_mul_of_pos_left (hj'.trans_lt hu) hd
      _ = 2 * S.D * √(n : ℝ) := by ring
      _ < √(n : ℝ) * √(n : ℝ) := mul_lt_mul_of_pos_right hs1 (by positivity)
      _ = _ := Real.mul_self_sqrt (by positivity)
    exact_mod_cast this
  obtain ⟨_,hbar⟩ := S.bar_order (hfit i le_rfl)
  have hlast : √(n:ℝ) ≤ S.J n (S.bar n) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*S.D)
    refine le_trans ?_ hbar
    exact (mul_le_mul_of_nonneg_right hs1.le (sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  have hw := window_root S.ha hn hl hlast
    (le_trans hs2 (log_le_log (by positivity) hlast))
  exact fun p => ((div_le_iff₀' hp).mp (hr.trans hw)).trans (S.compare p _ hl hd').1

theorem found : ∀ᶠ n : ℕ in atTop, ∀ p, S.Found n p := by
  have hd := S.hD
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [S.endpoint_diverges (1+S.ρ),start_order S.hd S.e,
    log_power_small (prefactor S.d S.e) (1/2) (by norm_num : (0:ℝ) < 1/2),
    hs.eventually (eventually_gt_atTop (2*S.D)),
    (tendsto_log_atTop.comp hs).eventually (eventually_ge_atTop 1),
    (start_top S.hd S.e).eventually (eventually_ge_atTop S.D),
    ll_top.eventually (eventually_ge_atTop 0),
    ll_top.eventually (eventually_ge_atTop ((1+S.ρ) / S.lo)),
    eventually_gt_atTop 0] with n hend ho ht hs1 hs2 hd' hl hr hn
  rw [← sqrt_eq_rpow, ← sqrt_eq_rpow] at ht
  obtain ⟨i,hi,hu,_⟩ := S.dyadic (ho.2.trans ht)
  have hfit : ∀ j ≤ i, S.k n j < n := by
    intro j hj
    have hj' : (S.J n j : ℝ) ≤ S.J n i := by exact_mod_cast (S.Jmono n).monotone hj
    have : (S.k n j : ℝ) < n := calc
      _ ≤ S.D * S.J n j := S.few ..
      _ < S.D * (2 * √(n : ℝ)) := mul_lt_mul_of_pos_left (hj'.trans_lt hu) hd
      _ = 2 * S.D * √(n : ℝ) := by ring
      _ < √(n : ℝ) * √(n : ℝ) := mul_lt_mul_of_pos_right hs1 (by positivity)
      _ = _ := Real.mul_self_sqrt (by positivity)
    exact_mod_cast this
  intro p
  have hx : S.cross n p (S.bar n) := ⟨le_rfl,hend p⟩
  obtain ⟨hh,_,hb⟩ := first_cross hx
  -- For nonmonotone K, bar alone need not control all earlier K.
  -- Localize the first crossing before the first J ≥ √n for this purpose.
  have hm : S.plus n p ≤ i := by
    by_contra! h
    have hw := window_root S.ha hn hl hi
      (le_trans hs2 (log_le_log (by positivity) hi))
    exact (hb i h).not_ge (((div_le_iff₀' S.lo_pos).mp (hr.trans hw)).trans
      (S.compare p i hl hd').1)
  exact ⟨hh,hb,fun j hj => hfit _ (hj.trans hm), (le_add_of_nonneg_right S.hρ.le).trans
    (hh.2.trans (S.compare p _ hl hd').2)⟩

theorem crossing_scale : ∀ᶠ n : ℕ in atTop, ∀ p,
    (n : ℝ) ≤ S.hi^2 * (log (log (n : ℝ)))^2 * log (n : ℝ) * (S.J n (S.plus n p) : ℝ)^S.β := by
  filter_upwards [S.found, eventually_gt_atTop 0, log_top.eventually (eventually_ge_atTop 1),
    ll_top.eventually (eventually_ge_atTop 0)] with n hf hn hl hll
  intro p
  have h := hf p
  have hj : 1 ≤ (S.J n (S.plus n p) : ℝ) := by exact_mod_cast S.Jpos ..
  have hjn : (S.J n (S.plus n p) : ℝ) < n := by
    exact_mod_cast (S.more ..).trans (h.fits _ le_rfl)
  have hs := pow_le_pow_left₀ zero_le_one h.big 2
  rw [one_pow, mul_pow, window_sq _ _ hj, ← mul_div_assoc, le_div_iff₀ (by positivity),
    one_mul] at hs
  refine hs.trans ?_
  have hjl := log_le_log (by linarith : 0 < (S.J n (S.plus n p) : ℝ)) hjn.le
  calc
    _ ≤ S.hi^2 * (log (log (n : ℝ))^2 * (S.J n (S.plus n p) : ℝ)^(2*S.a+2) *
        log (n : ℝ)) := by gcongr
    _ = _ := by unfold β; ring

theorem crossing_lower : ∀ᶠ n : ℕ in atTop, ∀ p,
    ((n : ℝ) / (S.hi^2 * log (log n)^2 * log n))^(1/S.β) ≤ S.J n (S.plus n p) := by
  have hp := S.hi_pos
  have hb := S.βpos
  filter_upwards [S.crossing_scale, ll_top.eventually_gt_atTop 0,
    log_top.eventually_gt_atTop 0] with n h hu hv
  intro p
  have hs := (div_le_iff₀' (by positivity : 0 < S.hi^2 * log (log n)^2 * log n)).mpr (h p)
  have hx := rpow_le_rpow (by positivity) hs (by positivity : 0 ≤ 1/S.β)
  rwa [← rpow_mul (by positivity), mul_one_div_cancel hb.ne', rpow_one] at hx

/-- The two logarithms in the crossing scale are subpolynomial. -/
theorem above_power {r A : ℝ} (hr : r*S.β < 1) (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, ∀ p, A * (n : ℝ)^r ≤ S.J n (S.plus n p) := by
  have hp := S.hi_pos
  have hs : 0 < (1-r*S.β)/2 := by linarith
  filter_upwards [S.crossing_lower, log_power_small (A^S.β * S.hi^2) 1 hs,
    log_power_small 1 2 hs, log_top.eventually_gt_atTop 0,
    ll_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hl hu hg hv hn'
  rw [rpow_one] at hl
  rw [one_mul,rpow_two] at hu
  have hll := (pow_le_pow_left₀ hv.le (log_le_self hg.le) 2).trans hu
  have hl' := mul_le_mul hl hll (by positivity) (by positivity)
  rw [← rpow_add (by positivity), add_halves] at hl'
  intro p
  refine le_trans ?_ (hn p)
  have hb := S.βpos
  have hnn : 0 < (n:ℝ) := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hb,
    ← rpow_mul (by positivity), one_div_mul_cancel hb.ne', rpow_one,
    mul_rpow hA.le (rpow_nonneg hnn.le r), ← rpow_mul hnn.le, le_div_iff₀ (by positivity)]
  calc
    _ = (A^S.β * S.hi^2 * log (n:ℝ) * log (log n)^2) * (n:ℝ)^(r*S.β) := by ring
    _ ≤ (n:ℝ)^(1-r*S.β) * (n:ℝ)^(r*S.β) := by gcongr
    _ = _ := by rw [← rpow_add hnn, sub_add_cancel, rpow_one]

end Scan
end AHT.RES
