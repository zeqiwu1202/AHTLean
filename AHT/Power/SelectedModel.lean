import AHT.Power.SelectedRates

/-!
# The selected model used in the feasible comparison

Every member of the family has its own law and L² space. Each event is
defined using the actual slot and dictionary, including Λ on the sample.
-/

namespace AHT.Power
noncomputable section
open Real MeasureTheory Filter Blocks Empirical
open scoped RealInnerProductSpace

universe u
variable {P I X W : Type*} {Z : Type u} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Z] {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {H : Classes I} {R : RES.Scan P} {s : Smoothness} {G : RES.Family R
    (fun p => (law p : Measure Z))}
  {C C₁ c b₀ B : ℝ}

structure Model (D : Design I X W Z) (H : Classes I) (G : RES.Family R
    (fun p => (law p : Measure Z))) (s : Smoothness) (C C₁ c b₀ B : ℝ) where
  hw : 3/4 + R.a < s.w
  hC : 0 ≤ C
  h₁ : 0 ≤ C₁
  hc : 0 < c
  hb : 0 < b₀
  hB : 0 ≤ B
  F : ∀ p, D.ConditionalDensity (law p : Measure Z) B
  S : ℕ → P → Set I
  hs : ∀ᶠ n in atTop, ∀ p, S n p ⊆ H.restricted ∧ PointwiseMeasurable (D.score '' (S n p))
  T : BasisData D G (R.chosen s) C
  enough : ∀ n, b₀*R.dimension s n ≤ G.retained (R.dimension s n)
  approx : T.approximates H c C₁ s.w
  entropy : ∃ C' : ℝ, 0 ≤ C' ∧ sieveEntropy D H.restricted C' s.q

/-- Published inequalities are explicit parameters. Tropp enters through
the matrix event of B.4. It is separate from the score bounds. -/
structure Inputs (D : Design I X W Z) (G : RES.Family R (fun p => (law p : Measure Z)))
    (s : Smoothness) : Prop where
  bousquet : Bousquet Z ℕ
  hanOne : ∀ a : ℝ, 1 ≤ a → HanOne.{u,0} (1/ratio s) a
  vdw : VanDerVaartWellner.{u,0}
  gine : ∃ c : ℝ, ∀ n : ℕ, GineNickl (Fin n → Z) ((X × W) × ℝ) c
  tropp : G.TroppInput

namespace Model
variable (M : Model D H G s C C₁ c b₀ B)

abbrev Y (n : ℕ) (p : P) :=
  M.T.geometry (b₀ := b₀) M.enough M.approx n p

def alternative (_M : Model D H G s C C₁ c b₀ B) (m : ℝ) (n : ℕ) :=
  (experiment D H law).alternative (m*s.δ n / c)

def size (n : ℕ) (p : P) (f : I) :=
  ‖projected (M.F p) (M.Y n p).instrument (D.eval f)‖

def meanEvent (A : ℝ) (n : ℕ) (p : P) :=
  {z : Fin n → Z | ∀ f ∈ M.S n p,
    ‖mean D (M.T.b n p) f z - population D (law p : Measure Z) (M.T.b n p) f‖ ≤
      A * (s.δ n + √(R.dimension s n / n : ℝ))}

def oracleEvent (n : ℕ) (p : P) :=
  {z : Fin n → Z | ∀ f ∈ M.S n p,
    1/8 * (n*M.size n p f^2 / √(R.dimension s n)) ≤ oracle D (M.Y n p).instrument z f}

def fitted (n : ℕ) (p : P) (z : Fin n → Z) (f : I) :=
  feasible D (M.T.b n p) (G.sample n p (R.chosen s n) z).Λ z f

def feasibleEvent (n : ℕ) (p : P) :=
  {z : Fin n → Z | ∀ f ∈ M.S n p,
    1/16 * (n*M.size n p f^2 / √(R.dimension s n)) ≤ M.fitted n p z f}

theorem selected (m : ℝ) :
    ∀ᶠ n in atTop, ∀ p ∈ (experiment D H law).alternative (m*s.δ n/c), ∀ f ∈ M.S n p,
      (m-C₁*b₀^(-s.w))*s.δ n ≤ M.size n p f := by
  filter_upwards [M.hs,R.dimension_bounds s M.hw,eventually_gt_atTop (0:ℕ)] with n h hh hn
  intro p hp f hf
  exact (M.Y n p).signal (M.F p) M.hC R.hD.le M.h₁ M.hc M.hb (s.positive hn) s.wpos
    hh.1 hp ((h p).1 hf)

def meanThreshold (A : ℝ) (n : ℕ) (p : P) :=
  let Bₙ := A * max (√(R.dimension s n / n : ℝ)) ((n:ℝ)^(-ratio s/(ratio s+1)))
  {z : Fin n → Z | ∀ f ∈ M.S n p,
    ‖mean D (M.T.b n p) f z - population D (law p : Measure Z) (M.T.b n p) f‖ ≤ Bₙ ∧
    ‖mean D (M.Y n p).instrument f z -
      projected (M.F p) (M.Y n p).instrument (D.eval f)‖ ≤ Bₙ}

theorem mean_threshold (ext : Inputs D G s) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ p,
      ((experiment D H law).sample p n).real (M.meanThreshold A n p)ᶜ ≤ ((n:ℝ)^4)⁻¹ := by
  obtain ⟨C',hc',he⟩ := M.entropy
  obtain ⟨D₀,hd,hh⟩ := effective_class s hc' he
  have hq := one_div_pos.mpr (ratio_pos s)
  have he' : sieveEntropy D H.restricted D₀ (1/ratio s) := by
    simpa only [sieveEntropy,if_neg hq.ne'] using hh
  obtain ⟨A,hA,ht⟩ := weighted_threshold D (C₀ := C) hq.le M.hB hd he' ext.bousquet
    (by simpa only [powerIndex,entropyConstant,if_neg hq.ne'] using
      ext.hanOne (max 1 (D₀*(B+1)^(1/ratio s))) (le_max_left _ _)) ext.vdw
  refine ⟨_,vectorFactor_pos R.hD hA,?_⟩
  have hw := s.wpos
  filter_upwards [M.hs,Selection.square R s M.hw,eventually_gt_atTop (0:ℕ),s.target_bounds,R.dimension_bounds s M.hw,
    RES.log_top.eventually_ge_atTop 1,RES.log_power_small 16 3 (by positivity : 0 < 1/(8*s.w)),
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (2*R.D)]
    with n h hs hn htarget hdim hlog hpoly hsize
  intro p
  have hj : 1 ≤ R.dimension s n := R.Jpos ..
  have hk : 1 ≤ R.k n (R.chosen s n) := (R.Jpos ..).trans (R.more ..)
  have hj' : 1 ≤ (R.dimension s n : ℝ) := by exact_mod_cast hj
  have hk' : 1 ≤ (R.k n (R.chosen s n) : ℝ) := by exact_mod_cast hk
  have hm : StronglyMeasurable[D.info] (fun z => M.T.b n p (D.w z)) :=
    (M.T.meas n p).comp_measurable (Measurable.of_comap_le le_rfl)
  have hu := (ht _ (M.F p) _ (h p).1 (h p).2 _ hk _ hm (fun _ => M.T.bound n p _)
    (M.T.dictionary n p).white n hn _ hk').2
  have hjk : (R.dimension s n : ℝ) ≤ (R.k n (R.chosen s n) : ℝ) := by
    exact_mod_cast (R.more n (R.chosen s n)).le
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast] at hpoly
  obtain ⟨hbudget,hkJ,hJn⟩ := vector_budget_K (by positivity : 0 < (n:ℝ))
    (ratio_pos s) hlog R.hD hj' hjk (R.few n (R.chosen s n)) hs hsize
    (hpoly.trans (htarget.1.trans hdim.1)) hA
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hu.trans (hkJ.trans hJn))
  intro z hz
  by_contra hno
  apply hz
  intro i hi
  have hraw : ‖mean D (M.T.b n p) i z - population D (law p : Measure Z) (M.T.b n p) i‖ ≤
      vectorFactor A R.D * max (√(R.dimension s n / n : ℝ)) ((n:ℝ)^(-ratio s/(ratio s+1))) := by
    rw [mean_deviation _ _ _ hn]
    exact le_of_not_gt fun hbad => hno ⟨i,hi,hbudget.trans_lt hbad⟩
  refine ⟨hraw,?_⟩
  rw [← (M.Y n p).pop_eq (M.F p) M.hC R.hD.le]
  exact (deviation_projection (M.Y n p).A (M.Y n p).T i z).trans hraw

theorem mean_uniform (ext : Inputs D G s) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : ℕ → Set P), (experiment D H law).high S (M.meanEvent A) := by
  obtain ⟨A,hA,h⟩ := M.mean_threshold ext
  refine ⟨A,hA,?_⟩
  intro S ε hε
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ)^4)⁻¹) atTop (nhds 0) :=
    ((tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  filter_upwards [h,hlim.eventually_lt_const hε,effective_rate s,eventually_gt_atTop (0:ℕ)]
    with n htail hl heq hn p _
  refine (measureReal_mono (Set.compl_subset_compl.mpr ?_) (measure_ne_top _ _)).trans
    ((htail p).trans hl.le)
  intro z hz i hi
  have hd : (n:ℝ)^(-ratio s/(ratio s+1)) ≤ s.δ n := by
    rw [heq]
    exact le_max_right _ _
  exact (hz i hi).1.trans (mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_left (s.positive hn).le)
      (hd.trans (le_add_of_nonneg_right (sqrt_nonneg _)))) hA.le)

end Model
end
end AHT.Power
