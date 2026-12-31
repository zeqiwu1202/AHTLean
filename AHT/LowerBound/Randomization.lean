import AHT.Main.Lower

/-! Parameter-independent randomization of every observation. -/
noncomputable section
open MeasureTheory Finset Filter
namespace AHT.LowerBound

structure Channel (Z U : Type*) [MeasurableSpace Z] [MeasurableSpace U] where
  noise : Measure U
  probability : IsProbabilityMeasure noise
  apply : Z × U → Z
  measurable : Measurable apply

namespace Channel
variable {Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U] (K : Channel Z U)
  (ρ : Measure Z) {n : ℕ}

instance : IsProbabilityMeasure K.noise := K.probability

def law := (ρ.prod K.noise).map K.apply

def sample (z : (Fin n → Z) × (Fin n → U)) (i : Fin n) := K.apply (z.1 i, z.2 i)

theorem sample_meas : Measurable (K.sample (n := n)) :=
  measurable_pi_lambda _ fun i => K.measurable.comp
    (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

variable [IsProbabilityMeasure ρ]

instance : IsProbabilityMeasure (K.law ρ) := Measure.isProbabilityMeasure_map
  K.measurable.aemeasurable

theorem integrate {f : Z → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ z, |f z| ≤ C) :
    ∫ z, f z ∂K.law ρ = ∫ z, ∫ u, f (K.apply (z,u)) ∂K.noise ∂ρ := by
  rw [law, integral_map K.measurable.aemeasurable hf.aestronglyMeasurable]
  apply integral_prod
  exact Integrable.of_bound (hf.comp K.measurable).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb (K.apply z))

theorem sample_law :
    Measure.pi (fun _ : Fin n => K.law ρ) =
      ((Measure.pi fun _ => ρ).prod (Measure.pi fun _ => K.noise)).map K.sample := by
  apply Measure.pi_eq
  intro s hs
  let t := Set.univ.pi s
  have ht : MeasurableSet t := MeasurableSet.univ_pi hs
  let M := (Measure.pi (fun _ : Fin n => ρ)).prod (Measure.pi (fun _ : Fin n => K.noise))
  have he (z : (Fin n → Z) × (Fin n → U)) :
      (K.sample ⁻¹' t).indicator (1 : (Fin n → Z) × (Fin n → U) → ℝ) z =
        ∏ i, (s i).indicator (1 : Z → ℝ) (K.apply (z.1 i,z.2 i)) := by
    by_cases h : ∀ i, K.apply (z.1 i,z.2 i) ∈ s i
    · have hh : z ∈ K.sample ⁻¹' t := fun i _ => h i
      simp [hh,h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    have hh : z ∉ K.sample ⁻¹' t := fun h => hi (h i (Set.mem_univ i))
    rw [Set.indicator_of_notMem hh, prod_eq_zero (mem_univ i)
      (Set.indicator_of_notMem hi _)]
  have hi : Integrable ((K.sample ⁻¹' t).indicator (1 : (Fin n → Z) × (Fin n → U) → ℝ)) M :=
    (integrable_const _).indicator (ht.preimage K.sample_meas)
  rw [Measure.map_apply K.sample_meas ht, ← Measure.pi_pi (fun _ => K.law ρ)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change M.real (K.sample ⁻¹' t) = _
  rw [← integral_indicator_one (ht.preimage K.sample_meas),Measure.pi_pi, ENNReal.toReal_prod]
  unfold M
  rw [integral_prod _ hi]
  simp only [he]
  have hprod (z : Fin n → Z) := integral_fintype_prod_eq_prod (μ := fun _ => K.noise)
    (fun (i : Fin n) (u : U) => (s i).indicator (1:Z → ℝ) (K.apply (z i,u)))
  simp only [hprod]
  rw [integral_fintype_prod_eq_prod (fun (i : Fin n) (z : Z) =>
    ∫ u, (s i).indicator (1:Z → ℝ) (K.apply (z,u)) ∂K.noise)]
  apply prod_congr rfl
  intro i _
  change _ = (K.law ρ).real (s i)
  rw [← integral_indicator_one (hs i), K.integrate ρ (f := (s i).indicator 1)
    (measurable_const.indicator (hs i)) (C := 1) (by
      intro z
      by_cases hz : z ∈ s i <;> simp [hz])]

def pull (T : Test (Fin n → Z)) : Test (Fin n → Z) where
  reject z := ∫ u, T.reject (K.sample (z,u)) ∂Measure.pi (fun _ => K.noise)
  measurable := (T.measurable.comp K.sample_meas).stronglyMeasurable.integral_prod_right'.measurable
  bounds z := by
    have hi : Integrable (fun u => T.reject (K.sample (z,u))) (Measure.pi fun _ => K.noise) :=
      Integrable.of_bound ((T.measurable.comp K.sample_meas).comp
        measurable_prodMk_left).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs,abs_of_nonneg (T.bounds _).1]
          exact (T.bounds _).2)
    refine ⟨integral_nonneg (fun _ => (T.bounds _).1), ?_⟩
    exact (integral_mono hi (integrable_const (1:ℝ)) (fun _ => (T.bounds _).2)).trans_eq
      (by simp)

theorem pull_mean (T : Test (Fin n → Z)) :
    (K.pull T).mean (Measure.pi (fun _ => ρ)) = T.mean (Measure.pi (fun _ => K.law ρ)) := by
  rw [Test.mean,Test.mean,K.sample_law,integral_map K.sample_meas.aemeasurable
    T.measurable.aestronglyMeasurable]
  symm
  apply integral_prod
  exact Integrable.of_bound (T.measurable.comp K.sample_meas).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (T.bounds _).1]
      exact (T.bounds _).2)

end Channel

variable {P Q Z U : Type*} [MeasurableSpace Z] [MeasurableSpace U]
    {K : Channel Z U} {M : Problem P Z} {N : Problem Q Z} {r : ℝ}

structure Transfer (K : Channel Z U) (M : Problem P Z) (N : Problem Q Z) (r : ℝ) where
  map : P → Q
  pos : 0 < r
  law : ∀ p, (N.law (map p) : Measure Z) = K.law (M.law p : Measure Z)
  null : ∀ p ∈ M.null, map p ∈ N.null
  distance : ∀ p, r * M.distance p ≤ N.distance (map p)

namespace Transfer
variable (H : Transfer K M N r) {n : ℕ}

theorem power (p : P) (T : Test (Fin n → Z)) :
    (K.pull T).mean (M.sample p n) = T.mean (N.sample (H.map p) n) := by
  rw [Problem.sample,Problem.sample,H.law]
  exact K.pull_mean _ T

include H in
theorem risk (T : Test (Fin n → Z)) (a : ℝ) :
    M.risk (K.pull T) a ≤ N.risk T (r * a) := by
  apply add_le_add
  · apply M.size_le _ (N.size_nonneg T)
    intro p hp
    rw [H.power p T]
    exact N.le_size T (H.null p hp)
  apply M.miss_le _ (N.miss_nonneg T _)
  intro p hp
  rw [H.power p T]
  exact N.le_miss T (p := H.map p)
    ((mul_le_mul_of_nonneg_left hp H.pos.le).trans (H.distance p))

include H in
theorem randomized (n : ℕ) (a : ℝ) :
    M.randomized n a ≤ N.randomized n (r * a) :=
  le_ciInf fun T => (M.randomized_le n a (K.pull T)).trans (H.risk T a)

include H in
theorem randomBound {rate : ℕ → ℝ} {α : ℝ} (h : M.randomBound rate α) :
    N.randomBound rate α := by
  obtain ⟨a,ha,hb⟩ := h
  obtain ⟨b,hab,hb'⟩ := exists_between hb
  refine ⟨r*a,mul_pos H.pos ha,hab.trans_le (le_liminf_of_le
    (isCoboundedUnder_ge_of_le atTop fun n =>
      (N.randomized_le_minimax n _).trans (N.minimax_le n _)) ?_)⟩
  filter_upwards [eventually_lt_of_lt_liminf hb'
    (isBoundedUnder_of_eventually_ge (.of_forall fun n => M.randomized_nonneg n _))] with n hn
  rw [mul_assoc]
  exact hn.le.trans (H.randomized n _)

end Transfer
end AHT.LowerBound
