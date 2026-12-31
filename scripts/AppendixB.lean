import AHT.Power.AdaptiveCanonical
import AHT.Power.AdaptiveLinear
import AHT.Power.BracketEntropy
import AHT.Power.FeasibleLower
import AHT.RES.Buffer
import AHT.RES.Endpoint
import AHT.RES.MatrixEvent
import AHT.Raw.Fluctuations
import AHT.Raw.Theorems
import AHT.Raw.SieveBounds
import AHT.Size.Comparison
import AHT.Size.DeJong
import AHT.Size.Grid
import AHT.Size.Marginal
import AHT.Size.Reference
import AHT.Size.StandaloneFit
import AHT.Size.StandaloneSupremum
import AHT.Size.StandaloneTransfer
import AHT.Size.Transfer
import AHT.UpperBound.Bridge
import AHT.UpperBound.MarginalOverlap
import AHT.UpperBound.RowSpace
import AHT.UpperBound.SelectedPair
import AHT.UpperBound.Threshold
import AHT.UpperBound.WeightedThreshold

/-!
Finite-sample identities, asymptotic bounds and distributional
properties of the test in Appendix B.
-/
noncomputable section
open Filter MeasureTheory Topology Real
namespace AHT.BReview

/-- The number of eligible slots is a filtered cardinal. -/
theorem count_iff {P : Type} (S : RES.Scan P) (n : ℕ) (f : ℕ → ℝ) :
    (S.slots n f).card = S.cutoff n f ↔ ∀ i < S.cutoff n f, S.k n i < n := by
  have h : S.slots n f ⊆ Finset.range (S.cutoff n f) := Finset.filter_subset _ _
  constructor
  · intro hc
    have he := Finset.eq_of_subset_of_card_le h (by rw [hc, Finset.card_range])
    intro i hi
    have hi' : i ∈ S.slots n f := he.symm ▸ (Finset.mem_range.mpr hi)
    exact (Finset.mem_filter.mp hi').2
  · intro ha
    have he : S.slots n f = Finset.range (S.cutoff n f) := by
      exact Finset.filter_true_of_mem (fun _ hi => ha _ (Finset.mem_range.mp hi))
    rw [he, Finset.card_range]

/-- Cardinality on the event of Lemma B.4. -/
theorem count_on_event {P : Type} {S : RES.Scan P} {n b : ℕ} {p : P} {f : ℕ → ℝ}
    (h : S.Localized b n p f) :
    S.minus b n p ≤ (S.slots n f).card ∧ (S.slots n f).card ≤ S.plus n p ∧
    ∀ i < S.cutoff n f, S.k n i < n := by
  have hc : (S.slots n f).card = S.cutoff n f := by rw [h.grid, Finset.card_range]
  exact ⟨hc.symm ▸ h.lo, hc.symm ▸ h.hi, (count_iff S n f).mp hc⟩

/-- The dimension count when K is nondecreasing on positive
indices (the dimension-choice remark). The candidate set is required
to be nonempty because otherwise its last element is undefined. -/
theorem count_monotone {P : Type} (S : RES.Scan P) {n : ℕ} (f : ℕ → ℝ)
    (hK : ∀ i j, 0 < i → i ≤ j → S.K i ≤ S.K j) (hne : ∃ i, S.k n i < n) :
    (S.slots n f).card = S.cutoff n f ∧
    (∀ i, i ∈ S.slots n f ↔ i < S.cutoff n f) ∧
    (∀ i, S.eligible n f i ↔ 1 ≤ i ∧ i ≤ S.bar n ∧ f i ≤ S.threshold n i) := by
  classical
  obtain ⟨j,hj⟩ := hne
  have hbar : S.bar n ≤ n := Nat.findGreatest_le n
  have hlast : S.k n (S.bar n) < n :=
    Nat.findGreatest_spec (P := fun i => S.k n i < n) ((S.below_bar hj).trans hbar) hj
  have fits (i : ℕ) (hi : i ≤ S.bar n) : S.k n i < n :=
    lt_of_le_of_lt (hK _ _ (S.Jpos n i) ((S.Jmono n).monotone hi)) hlast
  have hcut : S.cutoff n f ≤ S.bar n + 1 := by
    unfold RES.Scan.cutoff
    split
    · next hex => exact (S.below_bar (Nat.find_spec hex).2.1).trans (Nat.le_succ _)
    · exact le_rfl
  have prefixFits (i : ℕ) (hi : i < S.cutoff n f) := fits i (by omega)
  refine ⟨(count_iff S n f).mpr prefixFits, fun i => ?_, fun i => ?_⟩
  · simp only [RES.Scan.slots,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.left,fun hi => ⟨hi,prefixFits i hi⟩⟩
  · exact ⟨fun h => ⟨h.1,S.below_bar h.2.1,h.2.2⟩,
      fun h => ⟨h.1,fits i h.2.1,h.2.2⟩⟩

/-- Uniform power with a moving, nonempty alternative set. -/
theorem power_nonempty {P Z : Type} [MeasurableSpace Z] (M : Problem P Z)
    (T : ∀ n : ℕ, Test (Fin n → Z)) (δ : ℕ → ℝ) (n : ℕ)
    (h : (M.alternative (δ n)).Nonempty) :
    M.power T δ n =
      sInf ((fun p => (T n).mean (M.sample p n)) '' M.alternative (δ n)) := by
  obtain ⟨p,hp⟩ := h
  have hb : BddBelow ((fun p => (T n).mean (M.sample p n)) '' M.alternative (δ n)) :=
    ⟨0, by rintro _ ⟨q,_,rfl⟩; exact ((T n).mean_mem _).1⟩
  unfold Problem.power
  rw [csInf_insert hb (Set.Nonempty.image _ ⟨p,hp⟩)]
  exact min_eq_right ((csInf_le hb ⟨p,hp,rfl⟩).trans ((T n).mean_mem _).2)

/-- Uniformity means an eventual n independent of the varying law. -/
theorem uniform_order {P Z : Type} [MeasurableSpace Z] (M : Problem P Z)
    (S : ℕ → Set P) (A : Problem.Events P Z) :
    M.high S A ↔ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ p ∈ S n,
      (M.sample p n).real (A n p)ᶜ ≤ ε := by
  simp only [Problem.high, eventually_atTop]


open Power
section Bounded
variable {X : Type} [MeasurableSpace X] {G : Set (X → ℝ)} {K ε : ℝ}

/-- A nonempty bracket of width at most one around an element of a
bounded class has bounded endpoints, including at exceptional points. -/
theorem endpoints (b : Bracket X) {f : X → ℝ} (h : b.Contains f) (w : b.Narrow ε)
    (hw : ε ≤ 1) (hf : ∀ x, |f x| ≤ K) (x : X) :
    |b.lo x| ≤ K+1 ∧ |b.hi x| ≤ K+1 := by
  exact AHT.Raw.endpoints b h w hw hf x

theorem augmented_envelope (T : Power.Tree G) (h : ∀ f ∈ G, ∀ x, |f x| ≤ K) :
    ∀ f ∈ T.extended, ∀ x, |f x| ≤ K+1 := by
  rintro f (hf|hf) x
  · exact (h f hf x).trans (by linarith)
  obtain ⟨k,⟨t,s⟩,rfl⟩ := Set.mem_iUnion.mp hf
  let g := T.rep k t
  have he := endpoints _ (T.member k g) (T.width k g) (eta_le_one k) (h _ g.property) x
  cases s
  · exact he.1
  · exact he.2

/-- Preserve the cardinality. Every unused label can point to any
occupied bracket. No compactness of the function class is needed. -/
theorem bounded_cover (hc : Cover G ε) (h1 : ε ≤ 1) (hne : G.Nonempty)
    (h : ∀ f ∈ G, ∀ x, |f x| ≤ K) :
    ∃ c : Cover G ε, Fintype.card c.Index = Fintype.card hc.Index ∧
      ∀ i x, |(c.bracket i).lo x| ≤ K+1 ∧ |(c.bracket i).hi x| ≤ K+1 := by
  exact AHT.Raw.bounded_cover hc h1 hne h
end Bounded

/-- Lemma B.17 with bounded bracket endpoints and a uniform
choice of constants before all restricted subsets. For logarithmic
entropy first change the exponent to any positive q. -/
theorem B17_bounded {I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] {D : Design I X W Z} {H : Set I} {C q : ℝ}
    (hc : 0 ≤ C) {q₀ : ℝ} (hs : Regularization.BoundedEntropy D H C q₀)
    (hq : 0 < q) (hq₀ : q₀ = 0 ∨ q₀ = q) :
    ∃ A K : ℝ, 0 < A ∧ 0 ≤ K ∧ ∀ G : Set (X → ℝ), G.Nonempty →
      G ⊆ D.eval '' H → ∃ T : Power.Tree G,
      (∀ k, log (Fintype.card (T.Node k)) ≤ A * eta k ^ (-q)) ∧
      (∀ f ∈ T.extended, ∀ x, |f x| ≤ K) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : Cover T.extended ε,
        (∀ i x, |(c.bracket i).lo x| ≤ K ∧ |(c.bracket i).hi x| ≤ K) ∧
        log (Fintype.card c.Index) ≤ A * ε^(-q) := by
  obtain ⟨b,hb,hbound⟩ := hs.envelope
  have ent : ∃ C' : ℝ, 0 ≤ C' ∧ entropy (D.eval '' H) C' q := by
    have he := hs.entropy
    rcases hq₀ with e | e
    · subst q₀
      simp only [Empirical.sieveEntropy] at he
      refine ⟨C*(1+1/q),by positivity,log_entropy_as_power hc hq he⟩
    · subst q₀
      exact ⟨C,hc,by simpa only [Empirical.sieveEntropy, if_neg hq.ne'] using he⟩
  obtain ⟨C',hp,he⟩ := ent
  obtain ⟨A,hA,ht⟩ := nested_brackets hp hq he
  refine ⟨A,b+1+1,hA,by positivity,?_⟩
  intro G hg hsub
  obtain ⟨T,hcard,hent⟩ := ht G hg hsub
  have hf : ∀ f ∈ G, ∀ x, |f x| ≤ b := by
    intro g h
    obtain ⟨i,hi,rfl⟩ := hsub h
    exact hbound i hi
  have ha := augmented_envelope T hf
  refine ⟨T,hcard,fun f h x => (ha f h x).trans (by linarith),?_⟩
  intro ε hε h1
  obtain ⟨c,hw⟩ := hent ε hε h1
  obtain ⟨d,hd,hu⟩ := bounded_cover c h1 (hg.mono Set.subset_union_left) ha
  exact ⟨d,hu,by rw [hd]; exact hw⟩

/-- Strict margins for the terminal scales of B.16. Here q = d_R/p_R
and v = d_w/p_w. The rough branch includes the critical q=1. -/
theorem rough_margins {q v : ℝ} (hq : 1 ≤ q) (hl : q < v) (hv : v < 4/3) :
    0 < (2+q+q^2)/(2*(1+q)) - 3*v/4 ∧
    1/6 < 1+3*q/2-7*v/4 ∧
    0 < 2*q*(1+q) - (1+2*q)*v ∧
    0 < 2-q-v/2 := by
  have h0 : 0 < 2*(1+q) := by linarith
  have h1 : 1 ≤ (2+q+q^2)/(2*(1+q)) := by
    rw [le_div_iff₀ h0]
    nlinarith
  have h2 := mul_pos (show 0 < 1+2*q by linarith) (sub_pos.mpr hv)
  refine ⟨by linarith,by linarith,?_,by linarith⟩
  nlinarith [sq_nonneg (q-1)]

theorem smooth_margins {q v : ℝ} (hp : 0 < q) (hq : q < 1) (hl : q < v) (hv : v < 4/3) :
    0 < (1-q/2)*(v-q) ∧
    1+3*q^2/4-v*(2+3*q)/4 = (3*q-2)^2/12+(4/3-v)*(2+3*q)/4 ∧
    0 < 1+3*q^2/4-v*(2+3*q)/4 := by
  refine ⟨mul_pos (by linarith) (by linarith),by ring,?_⟩
  nlinarith [sq_nonneg (3*q-2),mul_pos (sub_pos.mpr hv) (show 0 < 2+3*q by linarith)]


/-- B.14, Step 1.2. Why the crude diagonal argument really loses order.
The exponent q is the original reciprocal smoothness, including zero. -/
theorem diagonal_limit {P : Type} (S : RES.Scan P) (s : Smoothness)
    (hw : 3/4 + S.a < s.w) (hq : s.q < 1/s.w) :
    Tendsto (fun n : ℕ => (n:ℝ) * s.δ n ^ 2 / S.dimension s n) atTop (𝓝 0) := by
  have hp := s.wpos
  have hq0 := s.hq
  let v := 1/s.w
  have hv : 0 < v := by unfold v; positivity
  change s.q < v at hq
  obtain ⟨u,hu,hu'⟩ := exists_between (show max (2+s.q) (2+v/2) < 2+v from
    max_lt (by linarith) (by linarith))
  obtain ⟨hqu,hvu⟩ := max_lt_iff.mp hu
  have hup : 0 < u := by linarith
  have hpow : 0 < (2+v)/u-1 := by rw [sub_pos,one_lt_div hup]; exact hu'
  have he : 0 < 1-(2+v/2)/u := by rw [sub_pos,div_lt_one hup]; exact hvu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop hpow).comp tendsto_natCast_atTop_atTop) ?_ ?_
  · exact .of_forall fun _ => by positivity
  filter_upwards [S.dimension_bounds s hw,RES.log_power_small 1 1 he,
    RES.log_top.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with n h hl hg hn
  have hn0 : 0 < (n:ℝ) := by positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd := s.positive hn
  have hdense : √(log (log (n:ℝ))) ≤ (n:ℝ)^(1-(2+v/2)/u) := by
    rw [one_mul,rpow_one] at hl
    have hs := sqrt_le_sqrt (log_le_self (show 0 ≤ log (n:ℝ) by linarith))
    have hl' : √(log (n:ℝ)) ≤ log (n:ℝ) := by
      rw [sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    exact hs.trans (hl'.trans hl)
  have hupp : s.δ n ≤ (n:ℝ)^(-1/u) := by
    apply max_le
    · apply max_le
      · apply (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hdense hn0.le)
          (by positivity : 0 ≤ 2*s.w/(4*s.w+1))).trans_eq
        rw [div_eq_mul_inv,← Real.rpow_neg_one,← rpow_add hn0,← rpow_mul hn0.le]
        congr 1
        unfold v
        field_simp
        ring
      · apply rpow_le_rpow_of_exponent_le hn1
        rw [min_eq_left hq.le,div_le_div_iff₀ (by positivity) hup]
        linarith
    · apply rpow_le_rpow_of_exponent_le hn1
      rw [div_le_div_iff₀ (by positivity) hup]
      linarith
  calc
    _ ≤ (n:ℝ) * s.δ n ^ 2 / s.δ n ^ (-v) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h.1
    _ = (n:ℝ) * s.δ n ^ (2+v) := by
      rw [rpow_neg hd.le,div_inv_eq_mul,mul_assoc,← rpow_two,← rpow_add hd]
    _ ≤ (n:ℝ) * ((n:ℝ)^(-1/u)) ^ (2+v) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hd.le hupp (by positivity)) hn0.le
    _ = (n:ℝ)^(-((2+v)/u-1)) := by
      rw [← rpow_mul hn0.le,show -((2+v)/u-1) = 1+(-1/u)*(2+v) by ring,rpow_add hn0,rpow_one]

/-- Lemma B.15, Step 4. Power bounds for a shell under the local
scale inequalities. -/
theorem shell_reduction {n J δ q : ℝ} (hn : 1 ≤ n) (hJ : 0 < J) (hd : 0 < δ)
    (hq : 0 < q) (hr : n⁻¹ ≤ δ^(2+q)) :
    (√J/n)^(1/(1+q)) / δ ≤ (√J*δ)^(1/(1+q)) ∧
    log n/(√n*δ) ≤ δ^(q/2)*log n ∧
    √J*(log n)^2/(n*δ) = (√J*δ)*(log n/(√n*δ))^2 :=
  AHT.Power.Linear.shell_reduction hn hJ hd hq hr

/-- The choices of η in Lemma B.7 give strict widths in both norms. -/
theorem strict_width {B ε : ℝ} (hb : 0 ≤ B) (he : 0 < ε) :
    B*(ε/(1+B)) < ε ∧ B*(ε^2/(1+B)) < ε^2 := by
  constructor <;> rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] <;> nlinarith

section Adjustment
open Raw RES NPQIV Covariance
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {U : Raw.System S X W}

/-- The same event as B.4 suffices simultaneously for every slot in the
law-dependent upper grid. Its complement bound is uniform in the law. -/
theorem no_adjustment (H : PopulationData U D law) (Q : U.Selection D)
    (ht : (H.family Q).TroppInput) {b : ℕ} (hb : S.Adequate b) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, (Empirical.iid (law p) n).real
      {z | (H.family Q).MatrixEvent b n p z ∧ ∀ i ≤ S.plus n p,
         let d := U.slot D n i
         Raw.Regular d z ∧ Ridge.adjust (empirical d.X d.X z) = empirical d.X d.X z ∧
         Ridge.adjust (empirical d.Y d.Y z) = empirical d.Y d.Y z ∧
         Raw.block d.ι (Ridge.adjust (empirical d.Y d.Y z)) = empirical d.W d.W z}ᶜ ≤ ε := by
  filter_upwards [S.small H.pos,(H.family Q).augmented_matrix_res_projector ht hb ε he]
    with n hs hm
  intro p
  refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr ?_)) (hm p)
  intro z hz
  refine ⟨hz, ?_⟩
  intro i hi
  let d := U.slot D n i
  have hr := H.regular Q (hs p i hi) (hz.primitive i hi)
  have hk := Ridge.unchanged _ hr.2.1
  exact ⟨hr, Ridge.unchanged _ hr.1, hk,
      (congrArg (Raw.block d.ι) hk).trans (Raw.empirical_first d.ι d.Y z).symm⟩

end Adjustment

open ProbabilityTheory Set AHT.Selection AHT.Empirical in
/-- B.7. Given the count, every measurable event of the ordered selected
tuple has the corresponding iid conditional probability. The family B
allows a different test set for each possible tuple length. -/
theorem tuple_given_count {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {E : Set Ω} (hE : MeasurableSet E)
    (hp : iid μ n (counted E n m) ≠ 0)
    (B : (k : ℕ) → Set (Fin k → Ω)) (hB : ∀ k, MeasurableSet (B k)) :
    (cond (iid μ n) (counted E n m)).real
        (⋃ s : Finset (Fin n), pattern E s ∩ extract s ⁻¹' B s.card) =
      (iid (cond μ E) m).real (B m) := by
  classical
  let U := ⋃ s : Finset (Fin n), pattern E s ∩ extract s ⁻¹' B s.card
  have hU : MeasurableSet U := MeasurableSet.iUnion fun s =>
    (pattern_meas s hE).inter ((hB _).preimage (measurable_pi_lambda _ fun i =>
      measurable_pi_apply _))
  have hu (s : Finset (Fin n)) (x : Fin n → Ω) (hx : x ∈ pattern E s) :
      x ∈ U ↔ extract s x ∈ B s.card := by
    constructor
    · intro h
      obtain ⟨t,ht,hb⟩ := mem_iUnion.mp h
      have he : t = s := Finset.ext fun i =>
        ((mem_pattern t x).mp ht i).symm.trans ((mem_pattern s x).mp hx i)
      subst t
      exact hb
    · exact fun hb => mem_iUnion.mpr ⟨s,hx,hb⟩
  let c (i : ℕ) := (iid (cond μ E) i).real (B i)
  let f := U.indicator (fun _ => (1:ℝ))
  let g : (Fin n → Ω) → ℝ := fun _ => c m
  haveI := cond_isProbabilityMeasure hp
  have hleft : (∫ x, f x ∂cond (iid μ n) (counted E n m)) =
      (cond (iid μ n) (counted E n m)).real U := by
    rw [show f = U.indicator (fun _ => (1:ℝ)) from rfl,integral_indicator hU]
    simp
  have hright : (∫ x, g x ∂cond (iid μ n) (counted E n m)) = c m := by simp [g]
  change _ = c m
  rw [←hleft,←hright]
  have hm : MeasurableSet (counted E n m) :=
    measurableSet_eq_fun (Dyadic.count_meas E n hE) measurable_const
  have hv : 0 < (iid μ n).real (counted E n m) :=
    ENNReal.toReal_pos hp (measure_ne_top _ _)
  have hf : Integrable f (iid μ n) := (integrable_const (1:ℝ)).indicator hU
  have hg : Integrable g (iid μ n) := integrable_const _
  rw [←mul_right_inj' hv.ne',←setIntegral_by_cond hp,←setIntegral_by_cond hp,
    ←integral_indicator hm,←integral_indicator hm,
    by_pattern hE (hf.indicator hm),by_pattern hE (hg.indicator hm)]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : iid μ n (pattern E s) = 0
  · simp [Measure.restrict_eq_zero.mpr hs]
  have hmem (x) (hx : x ∈ pattern E s) : x ∈ counted E n m ↔ s.card = m := by
    change Dyadic.count E n x = (m:ℝ) ↔ _
    rw [count_selected hx,Nat.cast_inj]
  by_cases hc : s.card = m
  · let V := extract s ⁻¹' B s.card
    have hlaw := extract_law μ s hE hs
    have hmV := (hB _).preimage hlaw.measurable
    have hprob : (cond (iid μ n) (pattern E s)).real V = c s.card := by
      unfold c V Measure.real
      rw [←hlaw.map_eq,Measure.map_apply hlaw.measurable (hB _)]
    haveI := cond_isProbabilityMeasure hs
    rw [setIntegral_congr_fun (pattern_meas s hE)
        (show Set.EqOn ((counted E n m).indicator f) (V.indicator (fun _ => (1:ℝ))) (pattern E s) from by
          intro x hx
          rw [indicator_of_mem ((hmem x hx).mpr hc)]
          simp only [f,V,indicator,hu s x hx,mem_preimage]),
      setIntegral_congr_fun (pattern_meas s hE)
        (show Set.EqOn ((counted E n m).indicator g) g (pattern E s) from
          fun x hx => indicator_of_mem ((hmem x hx).mpr hc) _),
      setIntegral_by_cond hs, setIntegral_by_cond hs g,integral_indicator hmV]
    unfold V at hprob
    simp [g,hprob,hc]
  · apply setIntegral_congr_fun (pattern_meas s hE)
    intro x hx
    rw [indicator_of_notMem (mt (hmem x hx).mp hc),indicator_of_notMem (mt (hmem x hx).mp hc)]

end AHT.BReview
