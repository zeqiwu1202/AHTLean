import AHT.RES.Start
import AHT.Size.Restricted
import AHT.Size.Covariance
import AHT.Size.Marginal

/-!
# Combining the restricted fit, coupling and operator transfer

Bound the expected maximum by Cauchy–Schwarz before applying Markov. Keep the two terms
until after summation, then use geometric growth and the grid cardinality.
-/

open Filter MeasureTheory Real Finset
open scoped Topology
noncomputable section
namespace AHT.Size.Comparison

theorem inverse_squares {G : Grid} {n : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ i ∈ G.slots n, (G.law n i).s ^ 2 = (G.law n 0).s ^ 2 * 2 ^ i) :
    (∑ i ∈ G.slots n, B / (G.law n i).s ^ 2) ≤ 2 * B / (G.law n 0).s ^ 2 := by
  have he (i : ℕ) (hi : i ∈ G.slots n) : B / (G.law n i).s ^ 2 =
      B / (G.law n 0).s ^ 2 * (1 / 2 : ℝ) ^ i := by
    rw [hd i hi, div_mul_eq_div_div, one_div, inv_pow, div_eq_mul_inv (B / _)]
  rw [sum_congr rfl he, ← mul_sum]
  have h := Transfer.geometric (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (G.plus n + 1)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ B / (G.law n 0).s ^ 2)).trans
    (le_of_eq ?_)
  ring

def maximum {E : Experiment} (G : Grid) (n : ℕ) (e : ℕ → E.Ω → ℝ) (ω : E.Ω) :=
  ⨆ i : G.slots n, |e i ω|

theorem expected_maximum {E : Experiment} {G : Grid} {n : ℕ} (e : ℕ → E.Ω → ℝ)
    (hi : ∀ i ∈ G.slots n, Integrable (fun ω => (e i ω)^2) E.P) :
    Integrable (maximum (E := E) G n e) E.P ∧
    (∫ ω, maximum (E := E) G n e ω ∂E.P) ≤ √(∑ i ∈ G.slots n, ∫ ω, (e i ω)^2 ∂E.P) := by
  let F := fun ω => ∑ i ∈ G.slots n, (e i ω)^2
  let M := maximum (E := E) G n e
  haveI : Nonempty (G.slots n) := ⟨⟨0,Grid.mem_slots.mpr (Nat.zero_le _)⟩⟩
  have hm : AEMeasurable M E.P := by
    apply AEMeasurable.iSup
    intro i
    simpa only [sqrt_sq_eq_abs] using (hi i i.property).aemeasurable.sqrt
  have h₀ (ω) : 0 ≤ M ω :=
    le_ciSup_of_le (Set.finite_range _).bddAbove (Classical.arbitrary (G.slots n)) (abs_nonneg _)
  have hs (ω) : M ω ^ 2 ≤ F ω := by
    have hf : 0 ≤ F ω := sum_nonneg (fun _ _ => sq_nonneg _)
    rw [← le_sqrt (h₀ ω) hf]
    apply ciSup_le
    intro i
    rw [le_sqrt (abs_nonneg _) hf,sq_abs]
    exact single_le_sum (fun j _ => sq_nonneg (e j ω)) i.property
  have hF : Integrable F E.P := integrable_finsetSum _ hi
  have hM : Integrable (fun ω => M ω ^ 2) E.P := by
    refine hF.mono' (hm.pow_const 2).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hs ω
  have h2 := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hM
  refine ⟨h2.integrable (by norm_num),?_⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := M) (g := fun _ => (1:ℝ)) (.of_forall h₀) (.of_forall fun _ => zero_le_one)
    (by simpa using h2) (memLp_const 1)
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,← sqrt_eq_rpow,rpow_two,
    sqrt_one] at hcs
  refine hcs.trans (sqrt_le_sqrt ((integral_mono hM hF hs).trans_eq ?_))
  exact integral_finsetSum _ hi

def combined (G : Grid) (n : ℕ) (B : ℝ) :=
  10 * B / (G.law n 0).s ^ 2 + 2 * B * (G.slots n).card / √(n:ℝ)

theorem sum_moments {G : Grid} {n : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ i ∈ G.slots n, (G.law n i).s ^ 2 = (G.law n 0).s ^ 2 * 2 ^ i) :
    (∑ i ∈ G.slots n, B * (5 / (G.law n i).s ^ 2 + 2 / √(n:ℝ))) ≤ combined G n B := by
  simp only [mul_add,←mul_div_assoc,sum_add_distrib,sum_const,nsmul_eq_mul]
  refine (add_le_add_left (inverse_squares (by positivity : 0 ≤ B*5) hd) _).trans_eq ?_
  unfold combined
  ring

theorem coupling_tail {E : Experiment} {G : Grid} {n : ℕ} {B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ i ∈ G.slots n, (G.law n i).s ^ 2 = (G.law n 0).s ^ 2 * 2 ^ i)
    (e : ℕ → E.Ω → ℝ)
    (hi : ∀ i ∈ G.slots n, Integrable (fun ω => (e i ω)^2) E.P)
    (he : ∀ i ∈ G.slots n, (∫ ω, (e i ω)^2 ∂E.P) ≤ B * (5 / (G.law n i).s ^ 2 + 2 / √(n:ℝ)))
    {t : ℝ} (ht : 0 < t) :
    E.P.real {ω | ∃ i ∈ G.slots n, t < |e i ω|} ≤ √(combined G n B) / t := by
  let M := maximum (E := E) G n e
  obtain ⟨hi',he'⟩ := expected_maximum (E := E) (G := G) (n := n) e hi
  have hs : {ω | ∃ i ∈ G.slots n, t < |e i ω|} ⊆ {ω | t ≤ M ω} := by
    rintro ω ⟨i, his, hgt⟩
    exact le_ciSup_of_le (f := fun j : G.slots n => |e j ω|) (Set.finite_range _).bddAbove (⟨i,his⟩ : G.slots n) hgt.le
  have hn : 0 ≤ᵐ[E.P] M := .of_forall fun ω =>
    le_ciSup_of_le (Set.finite_range _).bddAbove (⟨0,Grid.mem_slots.mpr (Nat.zero_le _)⟩ : G.slots n)
      (abs_nonneg _)
  refine (measureReal_mono (μ := E.P) hs).trans ?_
  rw [le_div_iff₀ ht,mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg hn hi' t).trans
    (he'.trans (sqrt_le_sqrt ((sum_le_sum he).trans (sum_moments hb hd))))

def quarter (n : ℕ) (δ : ℝ) := δ * shift n / 4

theorem quarter_pos {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, 0 < quarter n δ := by
  filter_upwards [logLogN.eventually (eventually_gt_atTop 0)] with n hn
  unfold quarter shift
  positivity

theorem squared_rate {G : Grid} (g : G.Growth) {B δ : ℝ} (hb : 0 ≤ B) (hd : 0 < δ) :
    Tendsto (fun n => combined G n B / (quarter n δ) ^ 2) atTop (𝓝 0) := by
  obtain ⟨c, hc, he⟩ := g.lower
  obtain ⟨C,hC,hcard⟩ := g.upper
  have h := ((isLittleO_log_rpow_rpow_atTop (3 / 2) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
    logN).const_mul (16 * (10*B/c+2*B*(C+1)) / δ ^ 2)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun _ => by unfold combined; positivity)
  filter_upwards [he, logLogN.eventually (eventually_gt_atTop 0),
    logN.eventually (eventually_ge_atTop 1),hcard,
    RES.log_power_small 1 (3/2) (by norm_num : (0:ℝ) < 1/2)] with n hn hl hl1 hcnt hsmall
  have hl' := zero_lt_one.trans_le hl1
  have hs := hn 0 (Grid.mem_slots.mpr (Nat.zero_le _))
  have hslots : ((G.slots n).card:ℝ) ≤ (C+1)*log n := by
    rw [Grid.slots,card_range]
    push_cast
    linarith
  rw [one_mul,show (3/2:ℝ) = 1+1/2 by norm_num,rpow_add hl',rpow_one,
    ←sqrt_eq_rpow,←sqrt_eq_rpow] at hsmall
  have hn' : 0 < √(n:ℝ) := (by positivity : 0 < log n * √(log n)).trans_le hsmall
  have h2 : 2*B*(G.slots n).card / √(n:ℝ) ≤ 2*B*(C+1) / √(log n) := by
    rw [div_le_div_iff₀ hn' (by positivity)]
    have hh : (G.slots n).card * √(log n) ≤ (C+1) * √(n:ℝ) := (mul_le_mul_of_nonneg_right hslots (sqrt_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsmall (by positivity))
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*B)]
  refine (div_le_div_of_nonneg_right (add_le_add (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ 10*B) (by positivity) hs) h2) (sq_nonneg _)).trans (le_of_eq ?_)
  have hw : (shift n)^2 = ((log (log (n : ℝ))) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [shift, ← rpow_mul_natCast hl.le, ← rpow_neg hl.le]
    norm_num
  simp only [Function.comp_apply, quarter, div_pow, mul_pow, hw, sqrt_eq_rpow]
  field_simp
  ring

theorem coupling_rate {G : Grid} (g : G.Growth) {B δ : ℝ} (hb : 0 ≤ B) (hd : 0 < δ) :
    Tendsto (fun n => √(combined G n B) / quarter n δ) atTop (𝓝 0) := by
  have h := (squared_rate g hb hd).sqrt
  rw [sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [quarter_pos hd] with n hn
  rw [sqrt_div (by unfold combined; positivity),sqrt_sq hn.le]

theorem transfer_rate {δ : ℝ} (hd : 0 < δ) (A : ℝ) :
    Tendsto (fun n => A / (quarter n δ * log (log (n : ℝ)))) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/4)).comp logLogN).const_mul
    (4 * A / δ)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [logLogN.eventually (eventually_gt_atTop 0)] with n hn
  have he : shift n * log (log (n : ℝ)) = log (log (n : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [shift, ← rpow_add_one hn.ne']
    norm_num
  simp only [Function.comp_apply, quarter, div_mul_eq_mul_div, mul_assoc δ, he, rpow_neg hn.le]
  field_simp


/-- Split at the deterministic comparator hₙ. The terms are the feasible
and oracle statistics at hₙ, the diagonal correction from the restricted
objective, and the events for controlling estimated instruments. -/
structure Split (E : Experiment) where
  fitted : ℕ → E.Ω → ℝ
  oracle : ℕ → E.Ω → ℝ
  diagonal : ℕ → E.Ω → ℝ
  good : ℕ → Set E.Ω
  cost : ℕ → ℝ
  exceptional : Set E.Ω

namespace Split
variable {E : Experiment} {G : Grid} {n : ℕ} (W : Split E)

def first (i : ℕ) (ω : E.Ω) := W.fitted i ω - W.oracle i ω
def second (i : ℕ) (ω : E.Ω) := W.oracle i ω - E.star i ω

theorem union (t : ℝ)
    (hm : ∀ i ∈ G.slots n, ∀ ω ∉ W.exceptional, E.feasible i ω ≤ W.fitted i ω + W.diagonal i ω + t)
    (hd : ∀ i ∈ G.slots n, ∀ ω ∉ W.exceptional, W.diagonal i ω ≤ t) :
    E.P.real (E.excess G n (4 * t)) ≤
      E.P.real {ω | ∃ i ∈ G.slots n, t < |W.first i ω|} +
      E.P.real {ω | ∃ i ∈ G.slots n, t < |W.second i ω|} +
      E.P.real W.exceptional := by
  have hs : E.excess G n (4 * t) ⊆
      {ω | ∃ i ∈ G.slots n, t < |W.first i ω|} ∪
      {ω | ∃ i ∈ G.slots n, t < |W.second i ω|} ∪ W.exceptional := by
    rintro ω ⟨i, hi, hω⟩
    by_cases he : ω ∈ W.exceptional
    · exact Or.inr he
    left
    by_cases h1 : t < |W.first i ω|
    · exact Or.inl ⟨i, hi, h1⟩
    refine Or.inr ⟨i, hi, ?_⟩
    have hv := (abs_le.mp (le_of_not_gt h1)).2
    unfold first at hv
    apply lt_of_lt_of_le _ (le_abs_self _)
    unfold second
    linarith [hm i hi ω he, hd i hi ω he]
  exact (measureReal_mono (μ := E.P) hs).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))

end Split

/-- Assumptions upstream of the last comparison. B.10 controls first.
The moment bounds use Overlap.second_bound and the eventual bound J ≤ √n. -/
structure Bounds {E : ℕ → Experiment} (G : Grid) (W : ∀ n, Split (E n)) (A B q : ℝ) : Prop where
  hA : 0 ≤ A
  hB : 0 ≤ B
  hq : q ∈ Set.Ico (0 : ℝ) 1
  dim : ∀ᶠ n in atTop, ∀ i ∈ G.slots n, (G.law n i).s ^ 2 = (G.law n 0).s ^ 2 * 2 ^ i
  criterion : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ i ∈ G.slots n, ∀ ω ∉ (W n).exceptional,
    (E n).feasible i ω ≤ (W n).fitted i ω + (W n).diagonal i ω + quarter n δ
  transfer : ∀ᶠ n in atTop, ∀ i ∈ G.slots n,
    Transfer.Majorized (E n).P ((W n).first i) ((W n).good i) ((W n).cost i)
  endpoint : ∀ᶠ n in atTop, ∀ i ∈ G.slots n,
    (W n).cost i ≤ A / log (log (n : ℝ)) * q ^ (G.plus n - i)
  integrable : ∀ᶠ n in atTop, ∀ i ∈ G.slots n, Integrable (fun ω => (W n).second i ω ^ 2) (E n).P
  moment : ∀ᶠ n in atTop, ∀ i ∈ G.slots n,
    (∫ ω, (W n).second i ω ^ 2 ∂(E n).P) ≤ B * (5 / (G.law n i).s ^ 2 + 2 / √(n : ℝ))
  operators : Tendsto (fun n => (E n).P.real {ω | ∃ i ∈ G.slots n, ω ∉ (W n).good i})
    atTop (𝓝 0)
  bad : Tendsto (fun n => (E n).P.real (W n).exceptional) atTop (𝓝 0)

theorem comparison {E : ℕ → Experiment} {G : Grid} {W : ∀ n, Split (E n)} {A B q : ℝ}
    (g : G.Growth) (h : Bounds G W A B q) {δ : ℝ} (hd : 0 < δ)
    (hdiag : ∀ᶠ n in atTop, ∀ i ∈ G.slots n, ∀ ω ∉ (W n).exceptional,
      (W n).diagonal i ω ≤ quarter n δ) :
    Tendsto (fun n => (E n).P.real ((E n).excess G n (δ * shift n))) atTop (𝓝 0) := by
  have hu := (((transfer_rate hd (A / (1 - q))).add h.operators).add
    (coupling_rate g h.hB hd)).add h.bad
  simp only [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_
  filter_upwards [quarter_pos hd, logLogN.eventually (eventually_gt_atTop 0), h.dim,
    h.criterion δ hd, h.transfer, h.endpoint, h.integrable, h.moment, hdiag]
      with n ht hr hdim hm hf hep hi he hdiag'
  have ha := Transfer.transfer_rate (G.plus n) (W n).first (W n).good (W n).cost hf hr
    (mul_pos ht hr) h.hq.1 h.hq.2 h.hA hep
  rw [mul_div_cancel_right₀ _ hr.ne'] at ha
  have hb := coupling_tail h.hB hdim (W n).second hi he ht
  have hs := (W n).union (quarter n δ) hm hdiag'
  rw [show 4 * quarter n δ = δ * shift n by unfold quarter; ring] at hs
  exact hs.trans (add_le_add_left (add_le_add ha hb) _)

end AHT.Size.Comparison
