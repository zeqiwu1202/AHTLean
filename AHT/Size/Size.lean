import AHT.Size.Array

/-! # Theorem 3.2(i) for triangular arrays of NPQIV designs -/

open Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace AHT.Size.Scan
open Coupling

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {m : ℕ} {p : ℕ → ι} {R : ∀ n, Row H X W Z n} {B C w₀ L b : ℝ}

namespace Array

/-- The C.1 optimization tolerance costs C²/(w√J). Its largest contribution
is at the smallest deterministic dimension. -/
theorem slack {g : Grid} (hg : g.Growth) {δ : ℝ} (hd : 0 < δ) (A : ℝ) :
    ∀ᶠ n in atTop, ∀ i ∈ g.slots n, A / (g.law n i).s ≤ Comparison.quarter n δ := by
  obtain ⟨c,hc,he⟩ := hg.lower
  have hl := ((isLittleO_log_rpow_rpow_atTop (3 / 2) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
    logN).const_mul (16 * A ^ 2 / (c * δ ^ 2))
  rw [mul_zero] at hl
  filter_upwards [he, logLogN.eventually (eventually_gt_atTop 0), Comparison.quarter_pos hd,
    logN.eventually (eventually_gt_atTop 0), hl.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hp ht hx hh
  intro i hi
  have hs : A ^ 2 / (g.law n i).s ^ 2 / (Comparison.quarter n δ)^2 ≤ 1 := by
    refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _)
      (by positivity) (hn i hi)) (sq_nonneg _)).trans (le_of_eq ?_ |>.trans hh.le)
    have hw : (shift n)^2 = ((log (log (n : ℝ))) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [shift, ← rpow_mul_natCast hp.le, ← rpow_neg hp.le]
      norm_num
    simp only [Function.comp_apply, Comparison.quarter, div_pow, mul_pow, hw, sqrt_eq_rpow]
    field_simp
    ring
  rw [← div_pow, div_le_one (pow_pos ht _)] at hs
  nlinarith

theorem bounds (hg : (reference S m p).Growth) (h : Array S m p R B C w₀ L) :
    Comparison.Bounds (E := fun n => (R n).experiment (reference S m p))
      (reference S m p) (fun n => (R n).split (reference S m p) C)
      (costFactor S B C w₀ L) (Row.factor B C / w₀^2) (1/2) := by
  refine ⟨h.cost_nonneg, div_nonneg (Row.factor_nonneg B C) (sq_nonneg _),
    by constructor <;> norm_num, Eventually.of_forall (fun n i _ => dyadic S m p n i),
    ?_, ?_, h.endpoint, ?_, ?_, h.operators, h.bad⟩
  · intro δ hd
    have hp := h.positive
    filter_upwards [h.valid, h.weight, slack hg hd (C^2 / w₀), eventually_gt_atTop 0]
      with n hn hw hs hn'
    intro i hi ω hω
    refine ((R n).compare_slack _ C hn' i ω ((hn i hi).fit ω hω)).trans
      (add_le_add_right ?_ _)
    refine le_trans ?_ (hs i hi)
    rw [div_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hp ((reference S m p).law n i).spos)
      (mul_le_mul_of_nonneg_right hw ((reference S m p).law n i).spos.le)
  · filter_upwards [h.valid, eventually_gt_atTop 0] with n hn hn'
    exact fun i hi => (hn i hi).transfer hn'
  · filter_upwards [h.valid] with n hn
    exact fun i hi => (hn i hi).integrable
  · filter_upwards [h.valid, h.weight, eventually_gt_atTop 0] with n hn hw hn'
    intro i hi
    exact ((hn i hi).moment hn' h.comparator).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (Row.factor_nonneg _ _) (pow_pos h.positive _)
        (pow_le_pow_left₀ h.positive.le hw 2)) (by positivity))

/-- The remaining diagonal inequality is stated before taking any
probability or asymptotic order. -/
def Diagonal (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) (R : ∀ n, Row H X W Z n) (C : ℝ) : Prop :=
  ∃ F w : ℝ, 0 ≤ F ∧ 1 / 2 < w ∧
    ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n, ∀ ω ∉ (R n).exceptional,
      ((R n).split (reference S m p) C).diagonal i ω ≤ F *
        DiagonalRate.expression n ((reference S m p).law n i).s w ((R n).slot i).d

theorem diagonal (h : Array S m p R B C w₀ L) (hd : Diagonal S m p R C) :
    DiagonalRate.Bounds (E := fun n => (R n).experiment (reference S m p))
      (reference S m p) (fun n => (R n).split (reference S m p) C) := by
  obtain ⟨F, w, hf, hw, hh⟩ := hd
  have hc := S.cap_pos
  have hl := h.constant
  refine ⟨max S.cap (L * S.cap), F, w, (fun n i => ((R n).slot i).d),
    hc.le.trans (le_max_left _ _), hf, hw, ?_, hh⟩
  filter_upwards [h.scale, size_scale S m p, logLogN.eventually (eventually_gt_atTop 0)]
    with n hs hj ht
  intro i hi
  exact ⟨(hj i hi).trans (div_le_div_of_nonneg_right (le_max_left _ _) ht.le),
    (hs i hi).trans ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) ht.le))⟩

def Dobler (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) (R : ∀ n, Row H X W Z n) : Prop :=
  ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n,
    Graph.Dobler (extension (R n).P n)
      (nullSample (R n).D (((R n).slot i).A ∘ ((R n).slot i).z) (R n).h)
      (((reference S m p).law n i).s ^ 2)

theorem conditions (h : Array S m p R B C w₀ L) (tail : Tails b) (dobler : Dobler S m p R)
    (hd : Diagonal S m p R C) :
    Conditions (fun n => (R n).experiment (reference S m p)) (reference S m p) := by
  refine ⟨growth S m p tail, buffer S m p, h.localized,
    Eventually.of_forall fun n => (R n).coupled _,
    ⟨_, _, _, _, h.bounds (growth S m p tail), h.diagonal hd⟩,
    ⟨Marginal.standardNormal, (B / w₀)^2, b, Graph.marginal_data
      ((one_le_div h.positive).mpr h.envelope) tail.pos (dimensions S m p) ?_⟩⟩
  filter_upwards [h.valid, h.weight, dobler] with n hn hw hd'
  exact fun i hi => ⟨(hn i hi).source h.positive hw (hd' i hi) (normal S m p tail n i)⟩

end Array

/-- Size for the measured rejection event of the feasible statistic,
uniform over the null laws indexed by ι. -/
theorem size [Nonempty ι] (S : RES.Scan ι) (m : ℕ) (R : ∀ n, ι → Row H X W Z n)
    (tail : Tails b)
    (dobler : ∀ p : ℕ → ι, Array.Dobler S m p (fun n => R n (p n)))
    (design : ∀ p : ℕ → ι, ∃ B C w₀ L,
      Array S m p (fun n => R n (p n)) B C w₀ L ∧
      Array.Diagonal S m p (fun n => R n (p n)) C)
    {α : ℝ} (hα : 0 < α) :
    limsup (fun n => ⨆ a, ((R n a).experiment (grid S m a)).rejectionProb (grid S m a) n α)
      atTop ≤ α := by
  refine size_from_finite_bounds (fun n a => (R n a).experiment (grid S m a)) (grid S m) ?_ hα
  intro p
  obtain ⟨_, _, _, _, h, hd⟩ := design p
  exact h.conditions tail (dobler p) hd

end AHT.Size.Scan
