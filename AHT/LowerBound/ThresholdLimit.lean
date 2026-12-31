import AHT.LowerBound.ThresholdResolution

/-! An asymptotic threshold lower bound for any problem realizing the
specified one-observation laws and the two concentration events. -/
noncomputable section
open Filter Topology Real
namespace AHT.LowerBound.Threshold
open Resolution

variable {Z Y : Type*} [MeasurableSpace Z] {M : Problem Y Z}
    {D n : ℕ} {s η c cD C a : ℝ}

def familyAt (M : Problem Y Z) (D : ℕ) (s η c cD C : ℝ) (n : ℕ) :=
  ∀ Q : Pair (order n), Nonempty
    (Experiment M Q (count D s n) cD (c * amplitude s η (count D s n) * Q.Δ)
      (C * amplitude s η (count D s n) / count D s n))

/-- The paper's TV remainder before simplifying it to 1/n. -/
theorem tv_rate {j : ℝ} (hj : j ≤ n) (hl : 1 ≤ log n) (hn : 0 < (n:ℝ)) :
    j * (1/(4:ℝ)^(order n+1)) ≤ (n:ℝ)^(1-4*log 16) ∧
    (n:ℝ)^(1-4*log 16) ≤ 1/n := by
  have h4 : 1 ≤ log 4 := (le_log_iff_exp_le (by norm_num : (0:ℝ) < 4)).mpr
    (by linarith [exp_one_lt_three])
  have h16 : log 16 = 2 * log 4 := by
    rw [show (16:ℝ) = 4^2 by norm_num,log_pow]; norm_num
  have ho : 8*log n ≤ (order n:ℝ) := by
    unfold order
    push_cast
    linarith [(L_bounds hl).2.1]
  constructor
  · refine (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 1/(4:ℝ)^(order n+1))).trans ?_
    rw [mul_one_div,←log_le_log_iff (by positivity) (by positivity),log_div hn.ne'
      (by positivity),log_pow,log_rpow hn,h16]
    push_cast
    nlinarith
  · rw [one_div,←rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (show 1 ≤ (n:ℝ) by linarith [log_le_self hn.le]) (by linarith)

theorem threshold_at (hD : 0 < D) (hs : 0 ≤ s) (hcD : 0 < cD)
    (hc : 0 < c) (hη : 0 < η) (hC : C * η ≤ 1) (ha : 0 < a)
    (hx : 1 ≤ effective n) (hl : 1 ≤ log n) (hj : (count D s n : ℝ) ≤ n)
    (hn : 0 < (n:ℝ)) {Q : Pair (order n)} (hq : a / order n ≤ Q.Δ)
    (family : familyAt M D s η c cD C n) :
    1 - loss D s cD a n - 1/n ≤ M.randomized n (scale D s c η a * thresholdRate s n) := by
  obtain ⟨E⟩ := family Q
  have h := E.randomized_bound (cells_pos _ _ _) hcD (sample_size hD hs hC hx hl)
    (distance_scale hD hs hc hη ha hx hl hq)
  apply le_trans _ h
  apply sub_le_sub (sub_le_sub_left (exceptional hcD ha hl hq D s) _) _
  have htv := tv_rate hj hl hn
  exact htv.1.trans htv.2

theorem threshold_limit (h : CaiLow) (hD : 0 < D) (hs : 0 ≤ s) (hcD : 0 < cD)
    (hc : 0 < c) (hη : 0 < η) (hC : C * η ≤ 1)
    (family : ∀ᶠ n in atTop, familyAt M D s η c cD C n) :
    M.riskToOne (thresholdRate s) := by
  obtain ⟨a,b,ha,_,N,hN⟩ := symmetric_priors h
  refine ⟨scale D s c η a, scale_pos D s hc hη ha, ?_⟩
  have ht : Tendsto (fun n : ℕ => 1 - loss D s cD a n - 1/n) atTop (𝓝 1) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (loss_tendsto hD hs hcD ha)).sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (.of_forall fun n => (M.randomized_le_minimax n _).trans (M.minimax_le n _))
  filter_upwards [family, effective_tendsto.eventually (eventually_ge_atTop 1),
    log_n_tendsto.eventually (eventually_ge_atTop 1), count_le hD hs,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop 0),
    order_tendsto.eventually (eventually_ge_atTop N),
    order_tendsto.eventually (eventually_gt_atTop 0)] with n f hx hl hj hn hN' ho
  obtain ⟨ρ,ξ,hρ,hξ,hm,hh,hq,_⟩ := hN (order n) hN' (even_two_mul _)
  have hp : 0 < a / order n := by positivity
  let Q : Pair (order n) := ⟨ρ,ξ,hρ,hξ,hm,hh,hp.trans_le hq⟩
  exact threshold_at hD hs hcD hc hη hC ha hx hl hj hn (Q := Q) hq f

end AHT.LowerBound.Threshold
