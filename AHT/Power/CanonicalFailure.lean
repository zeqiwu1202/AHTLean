import AHT.Power.CanonicalLimits

/-!
# Vanishing probabilities with explicit choices of tail parameters
-/

namespace AHT.Power.Parameters
noncomputable section
open Real Filter Topology Blocks

def baseFailure (D C τ x : ℝ) :=
  exp D * (2*(C+1)^2 / (τ*(1-τ))^2 / x^2) + 2*exp (-x)

theorem choose_x (D C τ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 1 < x ∧ baseFailure D C τ x < ε := by
  have ht : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hl : Tendsto (baseFailure D C τ) atTop (𝓝 0) := by
    simpa only [baseFailure,mul_zero,zero_add] using
      ((ht.const_div_atTop (2*(C+1)^2/(τ*(1-τ))^2)).const_mul (exp D)).add
      (tendsto_exp_neg_atTop_nhds_zero.const_mul 2)
  exact ((eventually_gt_atTop 1).and (hl.eventually_lt_const hε)).exists

variable {P : Parameters} {J L : ℕ → ℕ} {a D C τ q x B : ℝ} {n j l : ℕ}

theorem upper_base (hj : 1 ≤ j) (hC : 0 ≤ C) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (D : ℝ) :
    exp D * (2*(C*√j+1)^2 / (normalizer τ j)^2 / x^2) + 2*exp (-x) ≤
      baseFailure D C τ x := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hr : 1 ≤ √j := by simpa using sqrt_le_sqrt hj'
  have hn := mul_pos hτ.1 (sub_pos.mpr hτ.2)
  have hs := zero_lt_one.trans_le hr
  refine add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (exp_pos _).le) le_rfl
  unfold normalizer
  rw [mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := pow_le_pow_left₀ (show 0 ≤ C*√j+1 by positivity)
    (show C*√j+1 ≤ (C+1)*√j by linarith) 2
  rw [mul_pow] at ht
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (τ*(1-τ)))]

theorem rough_prob (V : InstrumentCount) (D q : ℝ) (hn : 1 ≤ n) (hj : 1 ≤ j)
    (hsmall : (j:ℝ)^2 ≤ n) (hl : 4*log n ≤ √j)
    (he : time n + 2 ≤ eta l^(-q))
    (hc : D * eta l^(-q) + time n ≤ countRate B * (n * eta l)) :
    roughProb B D q n j l (endTime D q n l) (blockTime n j) (V.count j) ≤ 5/(n:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hr : √j ≤ j := (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩)
  have ht : time n ≤ √j := by unfold time; linarith [log_nonneg hn']
  have hw := (width_bound hj).2.2
  have hu : (width j:ℝ) ≤ 2*n := by nlinarith
  have h₁ := exp_le_exp.mpr (show D*eta l^(-q)-(endTime D q n l - 2) ≤ -time n by
    unfold endTime; linarith)
  have h₂ := exp_le_exp.mpr (show D * eta l^(-q) - countRate B * (n * eta l) ≤ -time n by linarith)
  have h₃ := exp_le_exp.mpr (show (width j:ℝ)*log 5 - blockTime n j ≤ -time n by
    unfold blockTime
    linarith [mul_le_mul_of_nonneg_right hw (log_nonneg (by norm_num : (1:ℝ) ≤ 5))])
  have hjk : (j:ℝ) < V.count j := by exact_mod_cast V.extra j hj
  have h₄ := exp_le_exp.mpr (show -(V.count j:ℝ) ≤ -time n by linarith)
  unfold roughProb
  refine le_trans (show _ ≤ (3+2*n)*exp (-time n) by
    linarith only [h₁,h₂,mul_le_mul hu h₃ (exp_pos _).le (by positivity),h₄]) ?_
  rw [time_identity hn,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)^2-1 by nlinarith) (Nat.cast_nonneg (α := ℝ) n),
    mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (sq_nonneg (n:ℝ))]

theorem smooth_prob (D q : ℝ) (hn : 1 ≤ n) (hj : 1 ≤ j) (hsmall : (j:ℝ)^2 ≤ n)
    (hC : 0 ≤ C) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hc : D * eta l^(-q) + time n ≤ countRate B * (n * eta l)) :
    smoothProb B D C q (normalizer τ j) n j l x (time n) (time n) ≤
      baseFailure D C τ x + 3/(n:ℝ) := by
  have ht := exp_le_exp.mpr (show D * eta l^(-q) - countRate B * (n * eta l) ≤ -time n by linarith)
  refine add_le_add (upper_base hj hC hτ D) ?_
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ n by nlinarith) (exp_pos (-time n)).le
  refine le_trans (show _ ≤ (1+2*n)*exp (-time n) by linarith only [ht,hh]) ?_
  rw [time_identity hn,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (sq_nonneg (n:ℝ))]

theorem Terminal.large_entropy {L : ℕ → ℕ} (h : Terminal P a L) (ha : 0 < a) :
    ∀ᶠ n in atTop, time n + 2 ≤ eta (L n)^(-P.q) := by
  have ht : Growth P.R (-a*P.q) (fun n => (eta (L n)^(-P.q))⁻¹) := by
    refine (h.upper.rpow P.hq).eq ?_
    filter_upwards with n
    rw [rpow_neg (eta_pos _).le,inv_inv]
  exact (P.time_growth.add (Growth.fixed _ 2)).eventually_le ht
    (by linarith [mul_pos ha P.hq]) (.of_forall fun _ => rpow_pos_of_pos (eta_pos _) _)

theorem rough_parameters (V : InstrumentCount) (hj : P.grid J) (hq : 1 ≤ P.q) (D K C B c τ : ℝ)
    (hD : 0 < D) (hK : 0 < K) (hC : 1 ≤ C) (hB : 0 ≤ B) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) :
    ∀ᶠ n in atTop, ∃ l : ℕ, ∃ t s u : ℝ, 0 < t ∧ 0 ≤ s ∧ 1 ≤ u ∧
      roughThreshold K C P.q B c (normalizer τ (J n)) n (J n) (V.count (J n)) l t s u ≤ ζ * P.value J n ∧
      roughProb B D P.q n (J n) l t s u ≤ ε := by
  obtain ⟨L,hL,hw⟩ := hj.paper_rough hq
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 5
  have ht := hj.rough_limit V hL hq hw K C B c τ D hK hC hB hτ
  filter_upwards [hp.eventually_lt_const hε,ht.eventually_lt_const hζ,hj.target_pos,hj.pos,
    hj.dim_small,hj.dim_log,hL.large_entropy P.rough_pos,hL.count P.rough_pos D hB (P.rough_count hq),eventually_ge_atTop (1:ℕ)] with n he hr hv hJ hsm hlog hen hc hn
  have hh := eta_pos (L n)
  exact ⟨L n,endTime D P.q n (L n),blockTime n (J n),V.count (J n),
    by unfold endTime; positivity,block_nonneg _ _,by exact_mod_cast hJ.trans (V.extra _ hJ).le,
    ((div_lt_iff₀ hv).mp hr).le,(rough_prob V D P.q hn hJ hsm hlog hen hc).trans he.le⟩

theorem smooth_parameters (V : InstrumentCount) (hj : P.grid J) (hq : P.q < 1) (D K C B c τ : ℝ)
    (hK : 0 < K) (hC : 1 ≤ C) (hB : 0 ≤ B) (hτ : τ ∈ Set.Ioo (0:ℝ) 1) {ε ζ : ℝ} (hε : 0 < ε) (hζ : 0 < ζ) :
    ∀ᶠ n in atTop, ∃ l : ℕ, ∃ x s u : ℝ, 0 < x ∧ 0 ≤ s ∧ 0 ≤ u ∧
      edgeCoeff D P.q x * eta l^(-P.q) ≤ J n ∧
      (J n:ℝ)*(edgeCoeff D P.q x * eta l^(-P.q)) ≤ n ∧
      smoothThreshold D K C P.q B c (normalizer τ (J n)) n (J n) (V.count (J n)) l x s u ≤ ζ * P.value J n ∧
      smoothProb B D C P.q (normalizer τ (J n)) n (J n) l x s u ≤ ε := by
  obtain ⟨x,hx,hx'⟩ := choose_x D C τ (half_pos hε)
  obtain ⟨L,hL,hw⟩ := hj.paper_smooth hq
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 3
  have ht := hj.smooth_limit V hL hq hw K C B c τ D x hK hC hB hτ
  filter_upwards [hp.eventually_lt_const (half_pos hε),ht.eventually_lt_const hζ,hj.target_pos,
    hj.pos,hj.dim_small,hj.smooth_count hq hw D hB,hj.smooth_feasible hq hw D x,
    eventually_ge_atTop (1:ℕ)] with n he hr hv hJ hsm hc hf hn
  have hu := time_nonneg hn
  exact ⟨L n,x,time n,time n,zero_lt_one.trans hx,hu,hu,hf.1,hf.2,((div_lt_iff₀ hv).mp hr).le,
    (smooth_prob D P.q hn hJ hsm (zero_le_one.trans hC) hτ hc).trans (by linarith)⟩

end
end AHT.Power.Parameters
