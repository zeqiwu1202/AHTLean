import AHT.Power.PaperCritical
import AHT.Power.TerminalRates

/-!
# The terminal comparison errors are small relative to nδ²/√J
-/

namespace AHT.Power.Parameters
noncomputable section
open Real Filter Topology Blocks Empirical

variable {P : Parameters} {J L : ℕ → ℕ} {a : ℝ}

theorem Terminal.count_growth (h : Terminal P a L) (B : ℝ) :
    Growth P.R (P.R.b-a) (fun n => countThreshold B n (L n)) := by
  unfold countThreshold
  exact (((Growth.sample _).scale (B+1)).mul h.upper).weaken (by linarith)

namespace grid

variable (hj : P.grid J)
include hj

theorem normalizer_inv (τ : ℝ) :
    Growth P.R (-P.v/2) (fun n => (normalizer τ (J n))⁻¹) := by
  simp only [normalizer,mul_inv]
  exact hj.lower.inv_root.scale _

theorem normalizer_product (τ : ℝ) :
    Growth P.R (-P.R.b+ -P.v/2) (fun n => ((n:ℝ)*normalizer τ (J n))⁻¹) := by
  refine ((Growth.inv_sample P.R).mul (hj.normalizer_inv τ)).eq ?_
  filter_upwards with n
  rw [mul_inv]

theorem target_pos : ∀ᶠ n in atTop, 0 < P.value J n :=
  hj.target_large.eventually_gt_atTop 0

theorem rough_end (h : Terminal P P.rough L) (hq : 1 ≤ P.q) (D : ℝ)
    (hw : Rounded L (P.roughWidth J)) :
    Tendsto (fun n : ℕ => fourTerms n (J n) 1 (endTime D P.q n (L n)) / P.value J n)
      atTop (𝓝 0) := by
  have ht := h.end_growth D
  have h₁ := ((hj.rough_cover_limit hq hw).const_mul (D+1)).sqrt
  rw [mul_zero,sqrt_zero] at h₁
  have h₂ := (ht.scale (√1)).divide hj.lower.inv_root
  have h₃ := (ht.mul ht.root).divide (Growth.inv_sample P.R).inv_root
  have h₄ := (hj.upper.root.mul ht.sq).divide (Growth.inv_sample P.R)
  have hh := P.rough_node hq
  have hv := P.hv
  have hd := P.qd
  have hb : P.R.b = 2+P.d := rfl
  have hrest := hj.div_vanish (((h₂.smaller (by linarith)).add
    (h₃.smaller (by linarith))).add (h₄.smaller (by linarith)))
  have hl := h₁.add hrest
  rw [add_zero] at hl
  apply hl.congr'
  filter_upwards [hj.target_pos] with n hn
  rw [← mul_div_assoc, Real.sqrt_div' _ (sq_nonneg (P.value J n)), sqrt_sq hn.le]
  simp only [fourTerms,endTime,one_mul,add_div,add_assoc]

variable {K C B τ : ℝ}

theorem rough_error (V : InstrumentCount) (h : Terminal P P.rough L) (hq : 1 ≤ P.q)
    (hw : Rounded L (P.roughWidth J)) (hk : 0 < K) (hc : 1 ≤ C)
    (hb : 0 ≤ B) (hτ : τ ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n =>
      roughError n (C*√(J n)) (countThreshold B n (L n))
        (60*fullBudget K P.q C n (V.count (J n)) (V.count (J n)+(V.count (J n):ℝ)))
        (√(width (J n))*(2*gapBudget K P.q C n (V.count (J n))
          ((2*(B+1))*eta (L n)) (blockTime n (J n)))) (B*eta (L n)) /
      (n*normalizer τ (J n)) / P.value J n) atTop (𝓝 0) := by
  have hg := hj.upper.root.scale C
  have h₀ := (Growth.fixed P.R 1).weaken (show 0 ≤ P.v/2 by linarith [P.vpos])
  have hcK := hj.count_upper V
  have hs := ((hj.scalar_rough V hq).mul (Growth.sample P.R)).weaken
    (show 3*P.q/2-P.R.b+P.R.b ≤ 3*P.q/2 by linarith)
  have hdq : P.d = P.q := max_eq_left (by linarith [P.hv])
  have hbq : P.R.b = 2+P.q := by change 2+P.d = _; rw [hdq]
  have hn := (Growth.sample P.R).root.weaken (show P.R.b/2 ≤ 3*P.q/2 by linarith)
  have hrk := hcK.root.weaken (show P.v/2 ≤ 3*P.q/2 by linarith [P.hv])
  have hmean := (((hs.add hn).scale (thresholdConstant K P.q C)).add
    ((hn.add hrk).scale (thresholdConstant K P.q C))).scale 4
  have hlin := ((hcK.root.scale C).scale 16).mul hj.block_time
  have hgap := hmean.add (hlin.weaken (by linarith [P.hv]))
  have h₁ := ((hj.full V K C).scale 60).mul (hj.block.root.mul (hgap.scale 2))
  have h₂ := hg.mul (h.count_growth B)
  have h₃ := (Growth.sample P.R).mul (h.upper.scale B)
  have h₄ := ((hg.add h₀).scale 2).mul (h₂.add (h₃.weaken (by linarith [P.vpos])))
  have h₅ := (hg.sq.mul (h.count_growth B)).add
    (((Growth.sample P.R).mul (h.upper.scale B).sq).weaken
      (by linarith [P.vpos,P.rough_pos]))
  have hv := P.hv
  have hd := P.qd
  have hbr : P.R.b = 2+P.d := rfl
  have ha : P.rough = 2*(P.v-P.q) := rfl
  have hu := (h₁.smaller (q := P.R.b+P.d) (by linarith)).add
    ((h₄.smaller (by linarith [P.hqv])).add ((h₅.scale 2).smaller (by linarith [P.hqv])))
  obtain ⟨_,hp,hf⟩ := hu
  have hr := hj.div_vanish ((hf.divide (hj.normalizer_product τ)).smaller (by linarith))
  let E (n : ℕ) := 60*fullBudget K P.q C n (V.count (J n)) (V.count (J n)+(V.count (J n):ℝ)) *
    (√(width (J n))*(2*√(2*blockTime n (J n)*n*((2*(B+1))*eta (L n))))) /
      (n*normalizer τ (J n)) / P.value J n
  have ht : Tendsto E atTop (𝓝 0) := by
    let d := τ*(1-τ)
    have hd' : 0 < d := mul_pos hτ.1 (sub_pos.mpr hτ.2)
    have hF : 0 < factor K P.q C * (V.D+1) :=
      mul_pos (mul_pos (by norm_num) (thresholdConstant_pos hk hc _)) (by linarith [V.pos])
    refine squeeze_zero' ?_ ?_ (log_large.const_div_atTop
      (120*(factor K P.q C*(V.D+1))*√(4*(2*log 5+1)*(2*(B+1)))/d))
    · filter_upwards [hj.rough_full V hq hk hc,hj.target_pos] with n hn hv'
      have := hn.1
      unfold E normalizer
      change 0 ≤ _ / (_ * (d * _)) / _
      positivity
    · filter_upwards [hj.rough_full V hq hk hc,hj.target_pos,hj.pos,hw,
        log_large.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n hf' hv' hJ he hl hn
      exact rough_critical hn hJ hl hd' hv' hb hF hf'.1 hf'.2 he.1
  have hh := hr.add ht
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards with n
  unfold E roughError gapBudget meanCost
  ring

theorem smooth_error (V : InstrumentCount) (h : Terminal P P.smooth L) (hq : P.q < 1)
    (hw : Rounded L (P.smoothWidth J)) (hk : 0 < K) (hc : 1 ≤ C)
    (hb : 0 ≤ B) (hτ : τ ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n =>
      smoothError n (C*√(J n)) (countThreshold B n (L n))
        (C*√(J n)*fullBudget K P.q C n (V.count (J n)) (time n))
        (√(J n)*fullBudget K P.q C n (V.count (J n)) (time n)) (B*eta (L n)) /
      (n*normalizer τ (J n)) / P.value J n) atTop (𝓝 0) := by
  have hg := hj.upper.root.scale C
  have he := h.count_growth B
  have hv := P.vpos
  have hd := P.qd
  have hbr : P.R.b = 2+P.d := rfl
  have ha : P.smooth = 1+(P.v-P.d)/2 := rfl
  have hlow := (P.smooth_choice hq).positive
  have h₃ := hg.sq.mul he
  have h₄ := (Growth.sample P.R).mul (h.upper.scale B).sq
  have ht' := (h₃.add (h₄.weaken (by linarith))).scale 2
  have hh := ht'.divide (hj.normalizer_product τ)
  have hr := hj.div_vanish (hh.smaller (by linarith [P.twice_dim]))
  let E (n : ℕ) := 2*(countThreshold B n (L n)*(C*√(J n)*fullBudget K P.q C n (V.count (J n)) (time n)) +
    |(n:ℝ)-1| *(B*eta (L n)*(√(J n)*fullBudget K P.q C n (V.count (J n)) (time n)))) /
      (n*normalizer τ (J n)) / P.value J n
  have ht : Tendsto E atTop (𝓝 0) := by
    let d := τ*(1-τ)
    have hd' : 0 < d := mul_pos hτ.1 (sub_pos.mpr hτ.2)
    have hF : 0 < factor K P.q C := mul_pos (by norm_num) (thresholdConstant_pos hk hc _)
    have hc' := zero_le_one.trans hc
    refine squeeze_zero' ?_ ?_ ((tendsto_sqrt_atTop.comp log_large).const_div_atTop
      (2*((B+1)*C+B)*factor K P.q C/d))
    · filter_upwards [hj.smooth_full V hq hk hc,hj.target_pos] with n hn hv'
      have := hn.1
      have := eta_pos (L n)
      unfold E normalizer countThreshold
      change 0 ≤ _ / (_ * (d * _)) / _
      positivity
    · filter_upwards [hj.smooth_full V hq hk hc,hj.target_pos,hj.pos,hw,
        log_large.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n hf' hv' hJ he' hl hn
      exact smooth_critical hn hJ hl hd' hv' hb hc' hF hf'.1 hf'.2 he'.1
  have hv' := hr.add ht
  rw [add_zero] at hv'
  apply hv'.congr'
  filter_upwards with n
  unfold E smoothError
  ring

end grid
end
end AHT.Power.Parameters
