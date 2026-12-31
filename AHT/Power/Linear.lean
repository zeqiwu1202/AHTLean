import AHT.Power.ShellRates

/-!
# Lemma B.15, the simultaneous linear bound

The law, dimension, normalized instruments and restricted class can vary
with n. The large separation constant is chosen before any of them. For
logarithmic entropy first apply `log_entropy_as_power` at the desired
positive exponent. The only external concentration inputs are those of
the weighted threshold theorem.
-/

namespace AHT.Power

noncomputable section
open Real Filter MeasureTheory Blocks Linear
open scoped RealInnerProductSpace

def linearRate (n : ℝ) :=
  (2 + 1/log 2)*log n * (2*exp (-(4*log n)) + (n^4)⁻¹)

theorem linear_probability {q L n J δ m : ℝ} (s : Scale q L n J δ)
    (hm : 1 ≤ m) (hlog : 1 ≤ log n) :
    (log (2/(m*δ))/log 2+1) * (2*exp (-(4*log n)) + (n^4)⁻¹) ≤ linearRate n := by
  have hn := zero_lt_one.trans_le s.hn
  have hd := s.hd
  have hm' := zero_lt_one.trans_le hm
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hdiv : 2/(m*δ) ≤ 2*n := by
    have h := (inv_small s).trans (le_mul_of_one_le_left hd.le hm)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_comm₀ (by positivity) hn).mpr h) (by norm_num)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hh := div_le_div_of_nonneg_right (log_le_log (by positivity) hdiv) hl.le
  rw [log_mul (by norm_num) hn.ne',add_div,div_self hl.ne'] at hh
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,hlog]

theorem linearRate_zero : Tendsto (fun n : ℕ => linearRate n) atTop (nhds 0) := by
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h : Tendsto (fun n : ℕ => 3*(2+1/log 2)/(n:ℝ)^3) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hp
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [RES.log_top.eventually_ge_atTop 1] with n hn
    unfold linearRate
    have : 0 < log n := by linarith
    positivity
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  have he : exp (-(4*log n)) = ((n:ℝ)^4)⁻¹ := by
    rw [exp_neg,show 4*log n = log ((n:ℝ)^4) by rw [log_pow]; norm_num,exp_log (by positivity)]
  unfold linearRate
  rw [he]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_le_self hn'.le)
    (by positivity : 0 ≤ 2+1/log 2)) (by positivity)).trans_eq ?_
  field_simp
  ring

universe u
variable {I X W : Type*} {Z : Type u}
  [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z] [Nonempty X]
  (D : Design I X W Z) {S₀ : Set I} {C q v B L : ℝ}

def linearUniform (S₀ : Set I) (C₀ q v B L Λ m : ℝ) (n : ℕ) (ε : ℝ) :=
  ∀ (μ : Measure Z) [IsProbabilityMeasure μ] (F : D.ConditionalDensity μ B),
  ∀ S ⊆ S₀, PointwiseMeasurable (D.score '' S) →
  ∀ (J : ℕ) (δ : ℝ), Scale q L n J δ → Window q Λ n J δ → (J:ℝ) ≤ 2*δ^(-v) →
  ∀ (K : ℕ), 1 ≤ K → (K:ℝ) ≤ Λ*J →
  ∀ (U : Vec J →ₗᵢ[ℝ] Vec K) (b : W → Vec K), StronglyMeasurable b →
    (∀ w, ‖b w‖ ≤ C₀ * √K) →
    (∀ v, (∫ z, ⟪v,b (D.w z)⟫^2 ∂μ) = ‖v‖^2) →
  ∀ Q : W → Vec J, StronglyMeasurable Q → (∀ w, ‖Q w‖ ≤ C₀ * √J) →
    (∀ v, (∫ z, ⟪v,Q (D.w z)⟫^2 ∂μ) = ‖v‖^2) →
    (∀ v y, ⟪v,Q y⟫ = ⟪U v,b y⟫) →
    (∀ h ∈ S, m*δ ≤ ‖projected F Q (D.eval h)‖) →
      (Empirical.iid μ n).real (linearFailure F S Q n) ≤ ε

theorem linear_finite (C₀ L Λ : ℝ) (hΛ : 0 < Λ) (hq : 0 < q)
    (hqv : q < v) (hv : v < 4/3) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (he : entropy (D.eval '' S₀) C q)
    (bo : Empirical.Bousquet Z ℕ)
    (han₁ : Empirical.HanOne.{u,0} q (max 1 (C * (B+1)^q)))
    (vdw : Empirical.VanDerVaartWellner.{u,0}) :
    ∀ᶠ m in atTop, ∀ᶠ n : ℕ in atTop, linearUniform D S₀ C₀ q v B L Λ m n (linearRate n) := by
  have he' : Empirical.sieveEntropy D S₀ C q := by
    simpa only [Empirical.sieveEntropy,if_neg hq.ne'] using he
  obtain ⟨A,hA,T⟩ := Empirical.weighted_threshold D (C₀ := C₀) hq.le hb hc he' bo
    (by simpa only [Empirical.powerIndex,Empirical.entropyConstant,if_neg hq.ne'] using han₁) vdw
  obtain ⟨D₀,hD,ht⟩ := nested_brackets hc hq he
  have hD' : 0 ≤ D₀*(2*(1+B))^q := by positivity
  filter_upwards [eventually_ge_atTop (8:ℝ),paper_criterion hq hqv hv hA hD' L Λ] with m hm hm'
  filter_upwards [hm'] with n hcrit
  intro μ _ F S hS hs J δ s W hsel K hk hbk U b hmb hbb hvb Q hmQ hg hv heq hsep
  have hm₀ : 1 ≤ m := by linarith
  have hd := s.hd
  have hl := zero_lt_one.trans_le W.logs
  have hlog : 0 < log 2 := log_pos (by norm_num)
  rcases S.eq_empty_or_nonempty with h₀ | hne
  · simp only [linearFailure,h₀,Set.notMem_empty, false_and,exists_false,Set.setOf_false,
      measureReal_empty]
    unfold linearRate
    positivity
  obtain ⟨R,hr,_⟩ := ht (D.eval '' S) (hne.image _) (Set.image_mono hS)
  haveI := Measure.isProbabilityMeasure_map (μ := μ) D.state_meas.aemeasurable
  obtain ⟨h,hh⟩ := hne
  have hw := selected_instruments D hmQ hg hv
  have h1 := (hsep h hh).trans (hw.moment_norm F.outcomeKernel measurable_fst (D.eval_meas h)
    ⟨D.level.1.le,D.level.2.le⟩)
  have hew := width_bounds s W
  have hepos := (sq_pos_of_pos hd).trans_le hew.1
  have her : width n J δ ≤ m*δ/8 :=
    hew.2.1.trans ((div_le_self hd.le W.logs).trans (by nlinarith))
  have hn : 1 ≤ n := by exact_mod_cast s.hn
  have hjk : J ≤ K := by
    simpa only [Vec,finrank_euclideanSpace,Fintype.card_fin] using
      (LinearMap.finrank_le_finrank_of_injective (f := U.toLinearMap) U.injective)
  have htail := vector_tail s W (show (J:ℝ) ≤ K by exact_mod_cast hjk)
  have hcharge : 0 ≤ Linear.charge A Λ * √((J:ℝ)/n) := by
    unfold Linear.charge fluctuationFactor
    positivity
  have hf : 0 < directionFactor A Λ := by unfold directionFactor; positivity
  have hd' : 0 ≤ directionRate q n J := by unfold directionRate; positivity
  have hu : 1 ≤ 4 * log n := by linarith only [W.logs]
  exact (relative_of_threshold T F hS hs hmQ hg hv hn R hD.le hr hb hq
    (mul_pos (by linarith) hd) h1 hsep hepos her hu U b hmb hbb hvb heq hk
    (hu.trans htail.1) htail.2 hcharge (raw_budget s W hΛ hA (by exact_mod_cast hk) hbk)
    (mul_nonneg hf.le hd') (by positivity) (by positivity)
    (fun _ ht => direction_budget s W hΛ hA (by exact_mod_cast hk) hbk ht)
    (hcrit J δ s W hsel)).trans (linear_probability s hm₀ W.logs)

/-- Uniform convergence to zero, in epsilon form. In the selected pair
application `m = M - C`, where C does not depend on M. -/
theorem linear_uniform (C₀ L Λ offset : ℝ) (hΛ : 0 < Λ) (hq : 0 < q)
    (hqv : q < v) (hv : v < 4/3) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (he : entropy (D.eval '' S₀) C q)
    (bo : Empirical.Bousquet Z ℕ)
    (han₁ : Empirical.HanOne.{u,0} q (max 1 (C * (B+1)^q)))
    (vdw : Empirical.VanDerVaartWellner.{u,0}) :
    ∀ᶠ M in atTop, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, linearUniform D S₀ C₀ q v B L Λ (M-offset) n ε := by
  have ht : Tendsto (fun M : ℝ => M-offset) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b+offset)] with M hM
    exact le_sub_iff_add_le.mpr hM
  filter_upwards [ht.eventually (linear_finite D C₀ L Λ hΛ hq hqv hv hb hc he bo han₁ vdw)] with M hM
  intro ε hε
  filter_upwards [hM,linearRate_zero.eventually_lt_const hε] with n h hn
  intro μ _ F S hS hs J δ s W hsel K hk hbk U b hmb hbb hvb Q hm hg hv heq hsep
  exact (h μ F S hS hs J δ s W hsel K hk hbk U b hmb hbb hvb Q hm hg hv heq hsep).trans hn.le

end
end AHT.Power
