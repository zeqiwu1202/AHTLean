import AHT.Power.ChainSums

/-!
# Relative error from finitely many shells

The shell probability implies a uniform relative bound under one
deterministic inequality at the smallest radius. The logarithm at the
critical exponent uses the largest possible radius in the numerator.
-/
namespace AHT.Power

noncomputable section

variable {R r ε p q u a b c A F D κ : ℝ}

/-- Uniform numerator after comparison with the smallest radius. -/
def envelope (r ε p : ℝ) := sumRate (if p = 0 then 2 else r) ε p

theorem rate_relative (hr : 0 < r) (hle : r ≤ R) (hR : R ≤ 2) (hp : p ≤ 2)
    (he : 0 < ε) (her : ε ≤ r/8) :
    sumRate R ε p * r^2 ≤ envelope r ε p * R^2 := by
  have hR' := hr.trans_le hle
  have hr2 : r^2 ≤ R^2 := pow_le_pow_left₀ hr.le hle _
  by_cases h0 : p = 0
  · subst p
    simp only [envelope, if_true, sumRate, lt_self_iff_false, if_false]
    have ht := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hu := Real.log_le_log (div_pos hR' he) (div_le_div_of_nonneg_right hR he.le)
    have hv := Real.log_nonneg ((le_div_iff₀ he).mpr (by linarith : 1*ε ≤ 2))
    exact mul_le_mul (add_le_add_left (div_le_div_of_nonneg_right hu ht.le) 1)
      hr2 (by positivity) (by positivity)
  simp only [envelope, h0, if_false, sumRate]
  split
  next h =>
    have hd := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num : (1:ℝ) < 2) (neg_neg_of_pos h))
    have hm := Real.rpow_le_rpow_of_nonpos hr hle (sub_nonpos.mpr hp)
    rw [Real.rpow_sub hr, Real.rpow_sub hR', Real.rpow_two, Real.rpow_two,
      div_le_div_iff₀ (by positivity) (by positivity)] at hm
    rw [Real.div_rpow hR'.le (by positivity), Real.div_rpow hr.le (by positivity),
        div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hm (by positivity)) hd.le
  next h =>
    have ht := Real.one_lt_rpow (by norm_num : (1:ℝ)<2)
      (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) h0))
    have hd : 0 < (2:ℝ)^(-p) - 1 := sub_pos.mpr ht
    exact mul_le_mul_of_nonneg_left hr2 (by positivity)

def relativeNumerator (a b c A q r u ε κ : ℝ) :=
  8*b*Real.sqrt A*envelope r ε (1-q/2) + 8*c*A*envelope r ε (1-q) +
    8*(tailBound a b c u + 2*(b+c))*(r/2) + ε*κ

theorem relative_criterion (hr : 0 < r) (hle : r ≤ R) (hR : R ≤ 2)
    (he : 0 < ε) (her : ε ≤ r/8) (hq : 0 < q) (hA : 0 ≤ A) (hu : 1 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hcrit : relativeNumerator a b c A q r u ε κ ≤ r^2/16) :
    shellBound a b c A q R u ε + ε*κ ≤ R^2/16 := by
  have hR' := hr.trans_le hle
  have hp := tailBound_nonneg ha hb hc hu
  have h₁ := mul_le_mul_of_nonneg_left (rate_relative hr hle hR
    (show 1-q/2 ≤ 2 by linarith) he her) (by positivity : 0 ≤ 8*b*Real.sqrt A)
  have h₂ := mul_le_mul_of_nonneg_left (rate_relative hr hle hR
    (show 1-q ≤ 2 by linarith) he her) (by positivity : 0 ≤ 8*c*A)
  have h₃ := mul_le_mul_of_nonneg_left hle
    (by positivity : 0 ≤ 4*(tailBound a b c u + 2*(b+c))*r*R)
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hle 2)
    (by positivity : 0 ≤ ε*κ)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r^2)
  have h₅ := mul_le_mul_of_nonneg_right hcrit (sq_nonneg R)
  unfold relativeNumerator at h₅
  unfold shellBound
  linarith

def radius (r : ℝ) (i : ℕ) := 2^i * r

theorem radius_cover (hr : 0 < r) (h1 : r ≤ 1) :
    ∃ L : ℕ, (L:ℝ) ≤ Real.log (2/r) / Real.log 2 ∧
      (∀ i ≤ L, r ≤ radius r i ∧ radius r i ≤ 2) ∧
      (∀ x ∈ Set.Icc r (1:ℝ), ∃ i ≤ L, radius r i / 2 < x ∧ x ≤ radius r i) := by
  obtain ⟨L,hL,hL'⟩ := dyadic_scale hr h1
  rw [eta,inv_pow, inv_le_iff_one_le_mul₀ (by positivity), mul_comm] at hL
  rw [eta,inv_pow,← div_eq_mul_inv,lt_div_iff₀ (by positivity)] at hL'
  refine ⟨L, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)), ← Real.log_pow]
    exact Real.log_le_log (by positivity) ((le_div_iff₀ hr).mpr (by linarith))
  · intro i hi
    exact ⟨le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)),
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
        hr.le).trans (by linarith)⟩
  · intro x hx
    have h : ∃ i, x ≤ radius r i := ⟨L,hx.2.trans hL⟩
    refine ⟨Nat.find h,Nat.find_min' h (show x ≤ radius r L from hx.2.trans hL),
      ?_,Nat.find_spec h⟩
    generalize hk : Nat.find h = k
    cases k with
    | zero => simp only [radius,pow_zero,one_mul]; linarith [hx.1]
    | succ i =>
      have hl := lt_of_not_ge (Nat.find_min h (show i < Nat.find h by omega))
      unfold radius at hl ⊢
      rw [pow_succ]
      linarith

open MeasureTheory

variable {X Ω E : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {H : Set (X → ℝ)}
  [NormedAddCommGroup E]
  (P : Measure Ω) [IsFiniteMeasure P] (Y : Ω → H → E →+ ℝ) (μ : H → E)

def relativeBad : Set Ω := {ω | ∃ f, 1/4 < |Y ω f (μ f)| / ‖μ f‖ ^ 2}

/-- B.15 Step 4, with an explicit finite sample criterion at radius `r`. -/
theorem Tree.relative_probability (T : Tree H)
    (hr : 0 < r) (h1 : r ≤ 1) (hs : ∀ f, ‖μ f‖ ∈ Set.Icc r 1)
    (he : 0 < ε) (her : ε ≤ r/8) (hF : 0 ≤ F) (hl : MomentLipschitz μ F)
    (hD : 0 ≤ D) (hq : 0 < q) (hu : 1 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (ht : ∀ j, Real.log (Fintype.card (T.Node j)) ≤ D * eta j ^ (-q))
    (hdir : ∀ v t, 1 ≤ t → P.real (fixedBad Y (tailBound a b c) v t) ≤ Real.exp (-t))
    (hcrit : relativeNumerator a b c (D * (2 * (1+F)) ^ q) q r u ε κ ≤ r^2/16) :
    P.real (relativeBad Y μ) ≤ (Real.log (2/r) / Real.log 2 + 1) *
      (2*Real.exp (-u) + P.real (vectorBad Y κ)) := by
  obtain ⟨L,hL,hw,hcov⟩ := radius_cover hr h1
  let A := D * (2 * (1+F)) ^ q
  let B (i : ℕ) := shellBound a b c A q (radius r i) u ε + ε*κ
  let events (i : ℕ) := shellBad Y μ (radius r i) (B i)
  have hp (i : ℕ) (hi : i ∈ Finset.range (L+1)) :
      P.real (events i) ≤ 2*Real.exp (-u) + P.real (vectorBad Y κ) := by
    obtain ⟨hle,h2⟩ := hw i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    exact T.shell_bound P Y μ hκ hF (hr.trans_le hle) h2 he (by linarith)
      hl hD hq hu ha hb hc ht hdir
  have hsub : relativeBad Y μ ⊆ ⋃ i ∈ Finset.range (L+1), events i := by
    rintro ω ⟨f,hf⟩
    obtain ⟨i,hi,ht₁,ht₂⟩ := hcov _ (hs f)
    obtain ⟨hle,h2⟩ := hw i hi
    have hpos := hr.trans_le (hs f).1
    have hsquare := (lt_div_iff₀ (by positivity : 0 < ‖μ f‖^2)).mp hf
    refine Set.mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),f,⟨ht₁,ht₂⟩,?_⟩
    refine lt_of_le_of_lt (relative_criterion hr hle h2 he her hq (by positivity)
      hu ha hb hc hκ hcrit) ?_
    have hpos' := hr.trans_le hle
    nlinarith [sq_lt_sq₀ (by positivity : 0 ≤ radius r i/2) hpos.le |>.mpr ht₁]
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum hp).trans ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ]
  exact mul_le_mul_of_nonneg_right (add_le_add_left hL 1) (add_nonneg (by positivity)
    measureReal_nonneg)

end
end AHT.Power
