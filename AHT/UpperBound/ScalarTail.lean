import AHT.UpperBound.Depth
import AHT.UpperBound.VectorTail
import AHT.Power.BracketEntropy

/-! Scalar tail inequality with a constant uniform over directions,
sample size, conditional densities, and restricted sieves. -/
open MeasureTheory Filter Topology Real
noncomputable section
namespace AHT.Empirical

def thresholdConstant (K q C : ℝ) := 4*K*scaleConstant q C + 2 + 4*C

theorem thresholdConstant_pos {K C : ℝ} (hk : 0 < K) (hc : 1 ≤ C) (q : ℝ) :
    0 < thresholdConstant K q C := by
  have hs := scaleConstant_pos hc q
  have hp := zero_lt_one.trans_le hc
  unfold thresholdConstant
  positivity

theorem scalarRate_nonneg (q : ℝ) {n : ℕ} (hn : 0 < n) (L : ℝ) :
    0 ≤ scalarRate q n L := by
  unfold scalarRate
  split
  · exact rpow_nonneg (Nat.cast_nonneg n) _
  · exact mul_nonneg (correction_pos q hn).le (sqrt_nonneg _)

private theorem constant_bound {a b c x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    a*x + b*y + c*z ≤ (a+b+c)*(y+z+x) := by
  nlinarith [mul_nonneg ha hy, mul_nonneg ha hz, mul_nonneg hb hx,
    mul_nonneg hb hz, mul_nonneg hc hx, mul_nonneg hc hy]

theorem threshold_bound {L C K m q t : ℝ} {n : ℕ} (hc : 1 ≤ C)
    (hl : 1 ≤ L) (hk : 0 < K) (hn : 0 < n) (ht : 0 ≤ t)
    (hm : m / n ≤ 2 * (K * correction q n) * sumRate q n (depth C L)) :
    (2*m + √(2*t*n) + 4*(C*√L)*t)/n ≤
      thresholdConstant K q C * (Net.fluctuation n L t + scalarRate q n L) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hc' := zero_lt_one.trans_le hc
  have hs := scaleConstant_pos hc q
  have h₁ : 2*m/n ≤ 4*K*scaleConstant q C * scalarRate q n L := by
    rw [mul_div_assoc]
    have h := mul_le_mul_of_nonneg_left (sumRate_le hc hl hn q) (show 0 ≤ 4*K by positivity)
    linarith
  have h₂ : √(2*t*n)/n ≤ 2*√(t/n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    nlinarith
  have h₃ : 4*(C*√L)*t/n = 4*C*(√L*t/n) := by ring
  rw [add_div, add_div, h₃]
  apply (add_le_add (add_le_add h₁ h₂) le_rfl).trans
  exact constant_bound (by positivity) (by norm_num) (by positivity)
    (scalarRate_nonneg q hn L) (sqrt_nonneg _) (by positivity)

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] (D : Design H X W Z)

theorem countable_scores {S : Set H} (hne : S.Nonempty)
    (hs : Power.PointwiseMeasurable (D.score '' S)) :
    ∃ f : ℕ → H, (∀ i, f i ∈ S) ∧ ∀ h ∈ S, ∃ k : ℕ → ℕ,
      ∀ z, Tendsto (fun j => D.score (f (k j)) z) atTop (𝓝 (D.score h z)) := by
  obtain ⟨_, T, ht, hc, hd⟩ := hs
  obtain ⟨h,hh⟩ := hne
  obtain ⟨u,hu,_⟩ := hd _ ⟨h,hh,rfl⟩
  obtain ⟨g,hg⟩ := hc.exists_eq_range ⟨_,hu 0⟩
  have he (i : ℕ) : ∃ f ∈ S, D.score f = g i :=
    ht (by rw [hg]; exact Set.mem_range_self i)
  choose f hf hfg using he
  refine ⟨f,hf,?_⟩
  intro h' hh'
  obtain ⟨a,ha,hlim⟩ := hd _ ⟨h',hh',rfl⟩
  rw [hg] at ha
  choose k hk using fun i => Set.mem_range.mp (ha i)
  refine ⟨k,?_⟩
  simp_rw [hfg, hk]
  exact hlim


variable (μ : Measure Z) [IsProbabilityMeasure μ]

def deviation {n : ℕ} (r : Z → ℝ) (x : Fin n → Z) (h : H) :=
  (∑ i, center μ (weighted D r id) h (x i)) / n

theorem dense_limit {f : ℕ → H} {h : H} {k : ℕ → ℕ}
    (hd : ∀ z, Tendsto (fun j => D.score (f (k j)) z) atTop (𝓝 (D.score h z)))
    {r : Z → ℝ} {B : ℝ} (hm : Measurable r) (hb : ∀ z, |r z| ≤ B)
    {n : ℕ} (x : Fin n → Z) :
    |∑ i, center μ (weighted D r id) h (x i)| ≤ supSum (center μ (weighted D r f)) n x := by
  have he (z : Z) : Tendsto (fun j => weighted D r f (k j) z) atTop
      (𝓝 (weighted D r id h z)) := (hd z).const_mul (r z)
  have hi := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun j => weighted D r f (k j)) (f := weighted D r id h) (fun _ => B)
    (fun _ => (weighted_measurable D hm f _).aestronglyMeasurable) (integrable_const _)
    (fun _ => .of_forall fun z => by rw [Real.norm_eq_abs]; exact weighted_abs D hb f _ z)
    (.of_forall he)
  have hs : Tendsto (fun j => ∑ i, center μ (weighted D r f) (k j) (x i)) atTop
      (𝓝 (∑ i, center μ (weighted D r id) h (x i))) :=
    tendsto_finsetSum _ fun i _ => (he (x i)).sub hi
  exact le_of_tendsto hs.abs (.of_forall fun j =>
    sum_le_supSum (norm_center (weighted_abs D hb f)) n x (k j))

theorem scalar_tail {S : Set H} (hne : S.Nonempty)
    (hs : Power.PointwiseMeasurable (D.score '' S))
    (bo : Bousquet Z ℕ) {r : Z → ℝ} {L C K q t : ℝ}
    (hm : Measurable r) (hb : ∀ z, |r z| ≤ C*√L)
    (hiso : ∫ z, r z ^ 2 ∂μ = 1)
    (hc : 1 ≤ C) (hl : 1 ≤ L) (hk : 0 < K) {n : ℕ} (hn : 0 < n) (ht : 0 ≤ t)
    (bound : ∀ f : ℕ → H, (∀ i, f i ∈ S) → ∀ j, μ (Dyadic.cell r j) ≠ 0 → ∀ m : ℕ, 0 < m →
      (∫ x, supSum (weightedScore D (Dyadic.weight r j) f) m x
        ∂iid ((ProbabilityTheory.cond μ (Dyadic.cell r j)).prod coin) m) ≤ K * cellScale q m) :
    (iid μ n).real {x | ∃ h ∈ S, thresholdConstant K q C *
      (Net.fluctuation n L t + scalarRate q n L) < |deviation D μ r x h|} ≤ exp (-t) := by
  obtain ⟨f, hf, hd⟩ := countable_scores D hne hs
  have hp : 0 < C*√L := mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  have h₂ : MemLp r 2 μ := MemLp.of_bound hm.aestronglyMeasurable (C*√L)
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hsq (i : ℕ) : ∫ z, (weighted D r f i z)^2 ∂μ ≤ 1 := by
    rw [← hiso]
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) h₂.integrable_sq
    filter_upwards with z
    rw [weighted, mul_pow]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (D.score_bound _ _)
  have hmean := weighted_mean D μ hm (fun z => (hb z).trans (depth_le hc hl).1)
    h₂ hiso f hn hk (bound f hf)
  have hth := threshold_bound hc hl hk hn ht hmean
  have htail := concentration bo (weighted_measurable D hm f) hp (weighted_abs D hb f) hsq hn ht
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans htail
  rintro x ⟨h,hh,hx⟩
  obtain ⟨k,hk'⟩ := hd h hh
  have hu := hth.trans hx.le
  rw [deviation, abs_div, abs_of_pos (by positivity : (0:ℝ)<n)] at hu
  exact ((div_le_div_iff_of_pos_right (by positivity : (0:ℝ)<n)).mp hu).trans
    (dense_limit D μ hk' hm hb x)

end AHT.Empirical
