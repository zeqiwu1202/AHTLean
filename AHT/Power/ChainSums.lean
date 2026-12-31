import AHT.Power.ChainProbability

/-!
# The three deterministic sums in the shell bound

The square-root and linear terms generate different exponents. At exponent
zero the number of levels is controlled explicitly by the log of the ratio
of the radius to the terminal tolerance.
-/
namespace AHT.Power

noncomputable section

variable {R ε p A q u : ℝ} {L : ℕ}

theorem scale_pow_succ (hR : 0 < R) (p : ℝ) (i : ℕ) :
    scale R (i+1) ^ p = (2:ℝ)^(-p) * scale R i ^ p := by
  rw [scale_succ,div_eq_mul_inv,Real.mul_rpow (scale_pos hR i).le (by norm_num),
    Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),mul_comm]

theorem scale_sum_identity (hR : 0 < R) (p : ℝ) (L : ℕ) :
    (1 - (2:ℝ)^(-p)) * (∑ i ∈ Finset.range (L+1), scale R i ^ p) =
      (R/8)^p - scale R (L+1) ^ p := by
  rw [Finset.mul_sum]
  have hs (i : ℕ) : (1 - (2:ℝ)^(-p)) * scale R i ^ p =
      scale R i ^ p - scale R (i+1) ^ p := by rw [scale_pow_succ hR]; ring
  simp_rw [hs]
  have ht := Finset.sum_range_sub (fun i => -(scale R i ^ p)) (L+1)
  simp only [neg_sub_neg] at ht
  simpa only [scale,eta,pow_zero,mul_one] using ht

theorem num_levels (hR : 0 < R) (he : 0 < ε) (hl : ε / 2 ≤ scale R L) :
    (L:ℝ) ≤ Real.log (R/ε) / Real.log 2 := by
  have ht : (2:ℝ)^L ≤ R/ε := by
    rw [scale, eta, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hl
    rw [le_div_iff₀ he]
    linarith
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)), ← Real.log_pow]
  exact Real.log_le_log (by positivity) ht

/-- Constants are explicit, including at the critical exponent. -/
def sumRate (R ε p : ℝ) :=
  if 0 < p then (R/8)^p / (1-2^(-p))
  else if p = 0 then Real.log (R/ε) / Real.log 2 + 1
  else 2^(-p) * (ε/2)^p / (2^(-p)-1)

theorem scale_sum (hR : 0 < R) (he : 0 < ε) (hl : ε / 2 ≤ scale R L) (p : ℝ) :
    (∑ i ∈ Finset.range (L+1), scale R i ^ p) ≤ sumRate R ε p := by
  have hi := scale_sum_identity hR p L
  unfold sumRate
  split
  next hp =>
    have ht := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (neg_neg_of_pos hp)
    rw [le_div_iff₀ (sub_pos.mpr ht), mul_comm, hi]
    exact sub_le_self _ (Real.rpow_nonneg (scale_pos hR _).le _)
  next hp =>
    split
    next h0 =>
      subst p
      simpa using add_le_add_left (num_levels hR he hl) 1
    next h0 =>
      have hn : p < 0 := lt_of_le_of_ne (not_lt.mp hp) h0
      have ht := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) (neg_pos.mpr hn)
      rw [le_div_iff₀ (sub_pos.mpr ht)]
      rw [scale_pow_succ hR p] at hi
      have hu := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hl hn.le) (by positivity : 0 ≤ (2:ℝ)^(-p))
      linarith [Real.rpow_nonneg (by positivity : 0 ≤ R/8) p]

theorem linear_sum (hR : 0 < R) (L : ℕ) :
    ∑ i ∈ Finset.range L, scale R i * (1+i) ≤ R/2 := by
  have hh (k : ℕ) : ∑ i ∈ Finset.range k, scale R i * (1+i) +
      2 * scale R k * (2+k) = R/2 := by
    induction k with
    | zero => simp [scale,eta]; ring
    | succ i ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, scale_succ]
      linarith
  have hp := scale_pos hR L
  exact (le_add_of_nonneg_right (by positivity)).trans (hh L).le

theorem budget_sqrt (hA : 0 ≤ A) (hR : 0 < R) (hu : 1 ≤ u) (q : ℝ) (i : ℕ) :
    Real.sqrt (budget A q R u i) ≤
      Real.sqrt A * scale R i ^ (-(q/2)) + Real.sqrt u + 2 * i := by
  have hs := scale_pos hR i
  have hp : 0 ≤ u := by linarith
  have ht : Real.sqrt (A * scale R i ^ (-q)) = Real.sqrt A * scale R i ^ (-(q/2)) := by
    rw [Real.sqrt_mul hA,Real.sqrt_eq_rpow (scale R i ^ (-q)),← Real.rpow_mul hs.le,
      show (-q)*(1/2) = -(q/2) by ring]
  rw [← ht,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  have hi : (2 * (i:ℝ)) ≤ (2 * (i:ℝ)) ^ 2 := by
    cases i with
    | zero => norm_num
    | succ i => push_cast; nlinarith [(Nat.cast_nonneg (α := ℝ) i)]
  have hxy (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a^2 + b^2 ≤ (a+b)^2 := by
    nlinarith [mul_nonneg ha hb]
  refine le_trans ?_ (hxy _ _ (by positivity) (by positivity))
  refine add_le_add ?_ hi
  have hb : 0 ≤ A * scale R i ^ (-q) := by positivity
  simpa only [Real.sq_sqrt hb,Real.sq_sqrt hp] using
    hxy (Real.sqrt (A * scale R i ^ (-q))) (Real.sqrt u) (by positivity) (by positivity)

/-- The three coefficients incorporate all factors independent of `t`. -/
def tailBound (a b c t : ℝ) := a + b * Real.sqrt t + c * t

def shellBound (a b c A q R u ε : ℝ) :=
  8 * b * Real.sqrt A * sumRate R ε (1-q/2) +
  8 * c * A * sumRate R ε (1-q) +
  8 * (tailBound a b c u + 2*(b+c)) * (R/2)

variable {a b c : ℝ}

theorem tailBound_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ tailBound a b c t := by
  have hp : 0 ≤ t := by linarith
  unfold tailBound
  positivity

theorem charge (hA : 0 ≤ A) (hR : 0 < R) (hu : 1 ≤ u) (q : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (i : ℕ) :
    8 * scale R i * tailBound a b c (budget A q R u i) ≤
      8 * b * Real.sqrt A * scale R i ^ (1-q/2) +
      8 * c * A * scale R i ^ (1-q) +
      8 * (tailBound a b c u + 2*(b+c)) * (scale R i * (1+i)) := by
  have hs := scale_pos hR i
  have h₁ := mul_le_mul_of_nonneg_left (budget_sqrt hA hR hu q i)
    (by positivity : 0 ≤ 8 * scale R i * b)
  have hp := tailBound_nonneg ha hb hc hu
  have h₂ : 0 ≤ 8 * scale R i * (tailBound a b c u * i + 2*(b+c)) := by positivity
  have he (x : ℝ) : scale R i ^ (1-x) = scale R i * scale R i ^ (-x) := by
    rw [sub_eq_add_neg,Real.rpow_add hs,Real.rpow_one]
  rw [he,he]
  unfold tailBound at h₂ ⊢
  unfold budget
  unfold budget at h₁
  linarith

theorem charge_sum (hA : 0 ≤ A) (hR : 0 < R) (hu : 1 ≤ u) (q : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 < ε) (hl : ε / 2 ≤ scale R L) :
    (∑ i ∈ Finset.range (L+1), 8 * scale R i * tailBound a b c (budget A q R u i)) ≤
      shellBound a b c A q R u ε := by
  refine (Finset.sum_le_sum (fun i _ => charge hA hR hu q ha hb hc i)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum]
  have hp := tailBound_nonneg ha hb hc hu
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (scale_sum hR he hl _) (by positivity))
    (mul_le_mul_of_nonneg_left (scale_sum hR he hl _) (by positivity)))
    (mul_le_mul_of_nonneg_left (linear_sum hR _) (by positivity))

open MeasureTheory
variable {X Ω E : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {H : Set (X → ℝ)}
  [NormedAddCommGroup E] {F D κ : ℝ}
  (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → H → E →+ ℝ) (μ : H → E)

/-- B.15 through Step 3.3, as a reduction to the fixed-direction and
vector tail probabilities. All constants and the terminal error are retained. -/
theorem Tree.shell_bound (T : Tree H) (hκ : 0 ≤ κ) (hF : 0 ≤ F) (hR : 0 < R) (hR2 : R ≤ 2)
    (he : 0 < ε) (heR : ε ≤ R/8) (hl : MomentLipschitz μ F) (hD : 0 ≤ D)
    (hq : 0 < q) (hu : 1 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : ∀ j, Real.log (Fintype.card (T.Node j)) ≤ D * eta j ^ (-q))
    (hdir : ∀ v t, 1 ≤ t → P.real (fixedBad Y (tailBound a b c) v t) ≤ Real.exp (-t)) :
    P.real (shellBad Y μ R (shellBound a b c (D * (2 * (1+F)) ^ q) q R u ε + ε*κ)) ≤
      2 * Real.exp (-u) + P.real (vectorBad Y κ) := by
  obtain ⟨k,hk⟩ := start_level hF hR hR2
  obtain ⟨L,hL,hL'⟩ := end_level he heR
  have hA : 0 ≤ D * (2 * (1+F)) ^ q := by positivity
  refine le_trans (measureReal_mono ?_) (T.shell_probability P Y _ μ hκ hF hR hk hL'.le
    hl hD hq hu ht (fun _ => tailBound_nonneg ha hb hc) hdir)
  rintro ω ⟨f,hf,hbad⟩
  exact ⟨f,hf,lt_of_le_of_lt (add_le_add_left (charge_sum hA hR hu q ha hb hc he hL) _) hbad⟩

end
end AHT.Power
