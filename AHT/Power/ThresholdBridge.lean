import AHT.Power.Design
import AHT.Power.Blocks
import AHT.UpperBound.WeightedThreshold

/-!
# From the common weighted threshold theorem to the linear power bound

The original observation remains the sample variable. The joint law is
transported to the kernel representation only for calculating population
moments. The direction weight is the selected normalized instrument.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory Module Blocks
open scoped RealInnerProductSpace

variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {J n : ℕ} {B q A C : ℝ} {D : Design I X W Z} {μ : Measure Z}
  [IsProbabilityMeasure μ] {Q : W → Vec J} {S₀ S : Set I}

def selected (X : Type*) (Q : W → Vec J) (s : X × W) := Q s.2

theorem selected_instruments (D : Design I X W Z) (hm : StronglyMeasurable Q)
    (hg : ∀ r, ‖Q r‖ ≤ C * Real.sqrt J)
    (hv : ∀ v, (∫ z, ⟪v,Q (D.w z)⟫^2 ∂μ) = ‖v‖^2) :
    Instruments (μ.map D.state) (selected X Q) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) D.state_meas.aemeasurable
  have hq : StronglyMeasurable (selected X Q) := hm.comp_measurable measurable_snd
  have hs (v : Vec J) : StronglyMeasurable (fun s => ⟪v,selected X Q s⟫ ^ 2) :=
    (stronglyMeasurable_const.inner (𝕜 := ℝ) hq).pow 2
  refine ⟨hq,⟨_,fun s => hg s.2⟩,?_,?_⟩
  · intro v
    refine (integrable_const ((‖v‖ * (C*Real.sqrt J))^2)).mono'
      (hs v).aestronglyMeasurable (.of_forall fun s => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _))) _
  · intro v
    rw [integral_map D.state_meas.aemeasurable (hs v).aestronglyMeasurable]
    exact (hv v).le

def obs (D : Design I X W Z) (i : Fin n) (z : Fin n → Z) := D.observation (z i)

def projected (F : D.ConditionalDensity μ B) (Q : W → Vec J) (f : X → ℝ) :=
  moment (μ.map D.state) F.outcomeKernel (selected X Q) Prod.fst D.τ f

theorem image_meas (D : Design I X W Z) (S : Set I) : ∀ f ∈ D.eval '' S, Measurable f := by
  rintro f ⟨i,_,rfl⟩
  exact D.eval_meas i

theorem projected_deviation (F : D.ConditionalDensity μ B)
    (hw : Instruments (μ.map D.state) (selected X Q)) (z : Fin n → Z)
    (h : I) (hh : h ∈ S) (v : Vec J) :
    ⟪v,empirical (μ.map D.state) F.outcomeKernel (selected X Q) Prod.fst D.τ
      (obs D) z (⟨D.eval h,Set.mem_image_of_mem _ hh⟩ : D.eval '' S)⟫ =
    Empirical.deviation D μ (fun y => ⟪v,Q (D.w y)⟫) z h := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) D.state_meas.aemeasurable
  let r := fun y => ⟪v,Q (D.w y)⟫
  let f : D.eval '' S := ⟨D.eval h,Set.mem_image_of_mem _ hh⟩
  let Wt := weighted (H := D.eval '' S) (selected X Q) Prod.fst D.τ v f
  have hm : Measurable Wt := weighted_meas hw measurable_fst (image_meas D S) _ _ _
  have he (y : Z) : Wt (D.observation y) = Empirical.weighted D r id h y := by
    rw [Empirical.weighted,id_eq,D.power_score]
    rfl
  have ht (i : Fin n) : ⟪v,centered (μ.map D.state) F.outcomeKernel
      (selected X Q) Prod.fst D.τ (D.eval h) (obs D i z)⟫ =
      Empirical.center μ (Empirical.weighted D r id) h (z i) := by
    have hh' := weighted_center hw F.outcomeKernel measurable_fst (image_meas D S)
      ⟨D.level.1.le,D.level.2.le⟩ v f (D.observation (z i))
    refine hh'.symm.trans ?_
    change Wt (D.observation (z i)) -
      (∫ u, Wt u ∂((μ.map D.state) ⊗ₘ F.outcomeKernel)) = _
    rw [← F.joint_law,integral_map D.observation_meas.aemeasurable hm.aestronglyMeasurable]
    simp_rw [he]
    rfl
  rw [empirical,real_inner_smul_right,inner_sum,inv_mul_eq_div,Empirical.deviation]
  exact congrArg (· / (n:ℝ)) (Finset.sum_congr rfl fun i _ => ht i)

def scoreTail (A q : ℝ) (n J : ℕ) :=
  tailBound (A*Empirical.scalarRate q n J) (A/Real.sqrt n) (A*Real.sqrt J/n)

theorem scoreTail_eq (A q : ℝ) (n J : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    scoreTail A q n J t = A * (Net.fluctuation n J t + Empirical.scalarRate q n J) := by
  unfold scoreTail tailBound Net.fluctuation
  rw [Real.sqrt_div ht]
  ring

def relativeTest (A D q B : ℝ) (n J : ℕ) (r ε u : ℝ) :=
  relativeNumerator (A*Empirical.scalarRate q n J) (A/Real.sqrt n) (A*Real.sqrt J/n)
    (D*(2*(1+B))^q) q r u ε (terminalSize (scoreTail A q n J) u J) ≤ r^2/16

def linearFailure (F : D.ConditionalDensity μ B) (S : Set I) (Q : W → Vec J) (n : ℕ) :=
  {z : Fin n → Z | ∃ h ∈ S, 1/4 <
    |Empirical.deviation D μ (fun y => ⟪projected F Q (D.eval h),Q (D.w y)⟫) z h| /
      ‖projected F Q (D.eval h)‖^2}

variable [Nonempty X]

omit [Nonempty X] in
/-- The B.15 vector bound is applied before projecting to J coordinates. -/
theorem raw_remainder (T : Empirical.thresholdResult D S₀ q B C A)
    (F : D.ConditionalDensity μ B) (hS : S ⊆ S₀) (hs : PointwiseMeasurable (D.score '' S))
    (hw : Instruments (μ.map D.state) (selected X Q))
    {K : ℕ} (U : Vec J →ₗᵢ[ℝ] Vec K) (b : W → Vec K)
    (hm : StronglyMeasurable b) (hg : ∀ r, ‖b r‖ ≤ C * Real.sqrt K)
    (hv : ∀ v, (∫ z, ⟪v,b (D.w z)⟫^2 ∂μ) = ‖v‖^2)
    (he : ∀ v y, ⟪v,Q y⟫ = ⟪U v,b y⟫)
    (hn : 1 ≤ n) (hk : 1 ≤ K) {t κ : ℝ} (hu : 1 ≤ t)
    (hκ : 30*A * (Net.fluctuation n K (K+t) + Empirical.vectorRate q n K) ≤ κ) :
    (Empirical.iid μ n).real (vectorBad (projection
      (empirical (H := D.eval '' S) (μ.map D.state) F.outcomeKernel
        (selected X Q) Prod.fst D.τ (obs D))) κ) ≤ Real.exp (-t) := by
  have hi : StronglyMeasurable[D.info] (fun z => b (D.w z)) :=
    hm.comp_measurable (Measurable.of_comap_le le_rfl)
  have ht := (T μ F S hS hs K hk _ hi (fun _ => hg _) hv n hn t hu).2
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ht
  rintro z ⟨⟨_,i,hf,rfl⟩,v,hbad⟩
  refine ⟨i,hf,?_⟩
  by_contra! hsmall
  apply (not_le.mpr hbad)
  change |⟪v,_⟫| ≤ _
  rw [projected_deviation F hw z i hf v]
  simp_rw [he]
  rw [← Empirical.inner_vectorDev D μ (Q := fun z => b (D.w z)) (hm.comp_measurable D.w_meas) (fun _ => hg _)]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (U.norm_map _).le
    (hsmall.trans hκ) (norm_nonneg _) (norm_nonneg _))

theorem relative_of_threshold (T : Empirical.thresholdResult D S₀ q B C A)
    (F : D.ConditionalDensity μ B) (hS : S ⊆ S₀) (hs : PointwiseMeasurable (D.score '' S))
    (hm : StronglyMeasurable Q) (hg : ∀ r, ‖Q r‖ ≤ C * Real.sqrt J)
    (hv : ∀ v, (∫ z, ⟪v,Q (D.w z)⟫^2 ∂μ) = ‖v‖^2) (hn : 1 ≤ n)
    (R : Tree (D.eval '' S)) {D₀ r ε u : ℝ} (hD : 0 ≤ D₀)
    (ht : ∀ i, Real.log (Fintype.card (R.Node i)) ≤ D₀ * eta i ^ (-q))
    (hB : 0 ≤ B) (hq : 0 < q)
    (hr : 0 < r) (h1 : r ≤ 1) (hsep : ∀ h ∈ S, r ≤ ‖projected F Q (D.eval h)‖)
    (he : 0 < ε) (her : ε ≤ r/8) (hu : 1 ≤ u)
    {K : ℕ} (U : Vec J →ₗᵢ[ℝ] Vec K) (b : W → Vec K)
    (hb : StronglyMeasurable b) (hgb : ∀ r, ‖b r‖ ≤ C * Real.sqrt K)
    (hvb : ∀ v, (∫ z, ⟪v,b (D.w z)⟫^2 ∂μ) = ‖v‖^2)
    (hQ : ∀ v y, ⟪v,Q y⟫ = ⟪U v,b y⟫) (hk : 1 ≤ K)
    {κ t η : ℝ} (ht1 : 1 ≤ t) (hter : Real.exp (-t) ≤ η) (hp : 0 ≤ κ)
    (hκ : 30*A * (Net.fluctuation n K (K+t) + Empirical.vectorRate q n K) ≤ κ)
    {a d e : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he' : 0 ≤ e)
    (hcost : ∀ t : ℝ, 1 ≤ t →
      A*(Net.fluctuation n K t + Empirical.scalarRate q n K) ≤ tailBound a d e t)
    (hcrit : relativeNumerator a d e
      (D₀*(2*(1+B))^q) q r u ε κ ≤ r^2/16) :
    (Empirical.iid μ n).real (linearFailure F S Q n) ≤
      (Real.log (2/r)/Real.log 2 + 1) * (2*Real.exp (-u) + η) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) D.state_meas.aemeasurable
  have hw := selected_instruments D hm hg hv
  have h₀ : UnitTail (Empirical.iid μ n)
      (empirical (H := D.eval '' S) (μ.map D.state) F.outcomeKernel
        (selected X Q) Prod.fst D.τ (obs D)) (tailBound a d e) := by
    intro t ht v hu
    have hi : StronglyMeasurable[D.info] (fun z => b (D.w z)) :=
      hb.comp_measurable (Measurable.of_comap_le le_rfl)
    have hunit := (T μ F S hS hs K hk _ hi (fun _ => hgb _) hvb n hn t ht).1
      (U v) (by rw [U.norm_map,hu])
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hunit
    rintro z ⟨⟨_,i,hf,rfl⟩,hbad⟩
    rw [projected_deviation F hw z i hf v] at hbad
    simp_rw [hQ] at hbad
    exact ⟨i,hf,(hcost t ht).trans_lt hbad⟩
  have hsep' : ∀ f ∈ D.eval '' S, r ≤ ‖projected F Q f‖ := by
    rintro _ ⟨i,hi,rfl⟩
    exact hsep i hi
  have hraw := raw_remainder T F hS hs hw U b hb hgb hvb hQ hn hk ht1 hκ
  have hevent := R.quantile_relative (Empirical.iid μ n) hw F.kernel_bounded hB
    measurable_fst (image_meas D S) ⟨D.level.1.le,D.level.2.le⟩ (obs D) hr h1 hsep'
    he her hD hq hu ha hd he' ht h₀ hp (hraw.trans hter) hcrit
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hevent
  rintro z ⟨i,hi,hbad⟩
  refine ⟨⟨D.eval i,Set.mem_image_of_mem _ hi⟩,?_⟩
  rw [projected_deviation F hw z i hi]
  exact hbad

end
end AHT.Power
