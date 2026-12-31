import AHT.Size.RowMoments
import AHT.Size.ScanBridge

/-! # From matrix events to finite transfer bounds and localization -/

open Filter MeasureTheory ProbabilityTheory Real ContinuousLinearMap
open scoped Topology
noncomputable section
namespace AHT.Size.Scan
open Coupling

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]

/-- Conditions along a sequence of null laws. The same exceptional set can
be the union of several bad events. No stochastic independence is required
between the fitted operators, the random index and the observations. -/
structure Array (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) (R : ∀ n, Row H X W Z n)
    (B C w₀ L : ℝ) : Prop where
  adequate : S.Adequate m
  positive : 0 < w₀
  envelope : w₀ ≤ B
  comparator : 0 ≤ C
  constant : 0 < L
  weight : ∀ᶠ n in atTop, w₀ ≤ AHT.Size.weight (R n).D.τ
  valid : ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n,
    (R n).Valid (reference S m p) i B C
  dim : ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n,
    ((R n).slot i).K = S.k n i ∧ ((R n).slot i).d ≤ L * S.amplified n i
  cutoff : ∀ᶠ n in atTop, ∀ ω ∉ (R n).exceptional, ∃ σhat,
    (R n).jhat ω = S.cutoff n σhat ∧ ∀ i ≤ S.plus n (p n),
      |σhat i - S.σ (p n) (S.J n i)| ≤ L * S.noise n i
  aligned : ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n, ∀ ω ∉ (R n).exceptional,
    ‖((R n).slot i).B ω - ((R n).slot i).A‖ ≤ ((R n).slot i).d / 3
  bad : Tendsto (fun n => (extension (R n).P n).real (R n).exceptional) atTop (𝓝 0)

variable {S : RES.Scan ι} {m : ℕ} {p : ℕ → ι} {R : ∀ n, Row H X W Z n} {B C w₀ L : ℝ}

namespace Array

theorem negligible (h : Array S m p R B C w₀ L) {f : ∀ n, Set (Space Z n)}
    (he : ∀ᶠ n in atTop, f n ⊆ (R n).exceptional) :
    Tendsto (fun n => (extension (R n).P n).real (f n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.bad
    (Eventually.of_forall fun _ => measureReal_nonneg)
    (he.mono fun _ hn => measureReal_mono hn)

theorem localized (h : Array S m p R B C w₀ L) :
    Tendsto (fun n => ((R n).experiment (reference S m p)).P.real
      (((R n).experiment (reference S m p)).outside (reference S m p) n)) atTop (𝓝 0) := by
  refine h.negligible (f := fun n => ((R n).experiment (reference S m p)).outside
    (reference S m p) n) ?_
  filter_upwards [h.cutoff, h.adequate.localization h.constant] with n hn ht
  intro ω ho
  by_contra hx
  obtain ⟨σhat, hp, hs⟩ := hn ω hx
  have hu := ht (p n) σhat hs
  apply ho
  change S.minus m n (p n) ≤ (R n).jhat ω ∧ (R n).jhat ω ≤ S.plus n (p n)
  rw [hp]
  exact ⟨hu.lo,hu.hi⟩

theorem gram (h : Array S m p R B C w₀ L) :
    ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n, ∀ ω ∉ (R n).exceptional,
      ω ∈ ((R n).split (reference S m p) C).good i := by
  have hl := h.constant
  filter_upwards [h.aligned, h.valid, h.dim, S.amplified_small
    (div_pos (by norm_num : (0:ℝ) < 1) hl)] with n hn hv hd hs
  intro i hi ω he
  let a := (R n).slot i
  have hx : ‖a.B ω - a.A‖ ≤ a.d / 3 := hn i hi ω he
  have ha : ‖a.A‖ ≤ 1 := Projected.opNorm_le _ (hv i hi).rows
  have hu : a.d ≤ 1 := (hd i hi).2.trans
    ((lt_div_iff₀' hl).mp (hs (p n) i (Grid.mem_slots.mp hi))).le
  have hb : ‖a.B ω‖ ≤ 2 := by linarith [norm_sub_norm_le (a.B ω) a.A]
  exact (Projected.gram_bound a.A (a.B ω)).trans
    ((mul_le_mul (show ‖a.B ω‖ + ‖a.A‖ ≤ 3 by linarith) hx
      (norm_nonneg _) (by norm_num)).trans_eq (by change 3 * (a.d / 3) = a.d; ring))

theorem operators (h : Array S m p R B C w₀ L) :
    Tendsto (fun n => (extension (R n).P n).real {ω | ∃ i ∈ (reference S m p).slots n,
      ω ∉ ((R n).split (reference S m p) C).good i}) atTop (𝓝 0) := by
  refine h.negligible ?_
  filter_upwards [h.gram] with n hn
  rintro ω ⟨i, hi, hx⟩
  exact by_contradiction fun he => hx (hn i hi ω he)

theorem scale (h : Array S m p R B C w₀ L) :
    ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n,
      ((reference S m p).law n i).s * ((R n).slot i).d ≤
      L * S.cap / log (log (n : ℝ)) * (1 / 2 : ℝ) ^ ((reference S m p).plus n - i) := by
  filter_upwards [cost_scale S m p, h.dim] with n hc hd
  intro i hi
  refine (mul_le_mul_of_nonneg_left (hd i hi).2 ((reference S m p).law n i).spos.le).trans ?_
  rw [mul_left_comm, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (hc i hi) h.constant.le).trans_eq (mul_assoc _ _ _).symm

def costFactor (S : RES.Scan ι) (B C w₀ L : ℝ) :=
  (S.D + C ^ 2 + B) / w₀ * (L * S.cap)

theorem cost_nonneg (h : Array S m p R B C w₀ L) : 0 ≤ costFactor S B C w₀ L := by
  have hp := h.positive
  have hb := hp.trans_le h.envelope
  have hd := S.hD
  have hl := h.constant
  have hc := S.cap_pos
  unfold costFactor
  positivity

theorem endpoint (h : Array S m p R B C w₀ L) :
    ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n,
      ((R n).split (reference S m p) C).cost i ≤ costFactor S B C w₀ L /
        log (log (n : ℝ)) * (1 / 2 : ℝ) ^ ((reference S m p).plus n - i) := by
  have hp := h.positive
  have hb := hp.trans_le h.envelope
  have hD := S.hD
  filter_upwards [h.scale, h.dim, h.valid, h.weight] with n hs hd hv hw
  intro i hi
  let a := (R n).slot i
  let s := ((reference S m p).law n i).s
  have hpos : 0 < s := ((reference S m p).law n i).spos
  have hk : (a.K : ℝ) ≤ S.D * s ^ 2 := by
    dsimp only [a, s]
    rw [(hd i hi).1, rank]
    exact S.few _ _
  have hj : 1 ≤ s ^ 2 := by
    dsimp only [s]
    rw [rank]
    exact_mod_cast S.Jpos n i
  have hG : a.G ^ 2 ≤ B * s ^ 2 := (hv i hi).envelope
  have he : (a.K : ℝ) + C ^ 2 + a.G ^ 2 ≤ (S.D + C ^ 2 + B) * s ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hj (sq_nonneg C)]
  have hδ : 0 ≤ a.d := (hv i hi).d
  have ht : w₀ * s ≤ AHT.Size.weight (R n).D.τ * s := mul_le_mul_of_nonneg_right hw hpos.le
  refine (mul_le_mul (div_le_div_of_nonneg_left hδ (by positivity) ht) he (by positivity)
    (by positivity)).trans ?_
  calc
    _ = (S.D + C ^ 2 + B) / w₀ * (s * a.d) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hs i hi)
      (by positivity : 0 ≤ (S.D + C ^ 2 + B) / w₀)).trans_eq (by unfold costFactor; ring)

end Array
end AHT.Size.Scan
