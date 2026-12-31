import AHT.Size.Fit
import AHT.Size.Size

/-! # Discharging the diagonal hypothesis, including the exact median case -/

open Filter Real MeasureTheory
noncomputable section
namespace AHT.Size.Scan

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {m : ℕ} {p : ℕ → ι} {R : ∀ n, Row H X W Z n} {B C w₀ L b : ℝ}

namespace Array

def Empirical (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) (R : ∀ n, Row H X W Z n) : Prop :=
  ∃ E c w : ℝ, 0 ≤ E ∧ 0 < c ∧ 1 / 2 < w ∧
    ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n, ∀ ω ∉ (R n).exceptional,
      (R n).Errors (reference S m p) i ω E c w

theorem small (h : Array S m p R B C w₀ L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i ∈ (reference S m p).slots n, ((R n).slot i).d ≤ ε := by
  filter_upwards [h.dim, S.amplified_small (div_pos he h.constant)] with n hn hs
  intro i hi
  exact (hn i hi).2.trans ((lt_div_iff₀' h.constant).mp (hs (p n) i (Grid.mem_slots.mp hi))).le

theorem from_empirical (h : Array S m p R B C w₀ L) (e : Empirical S m p R) :
    Diagonal S m p R C := by
  obtain ⟨E, c, w, he, hc, hw, ht⟩ := e
  have hp := h.positive
  have hb := hp.trans_le h.envelope
  have hC := h.comparator
  refine ⟨Row.diagonalFactor B C E c / w₀, w,
    by unfold Row.diagonalFactor Row.fitFactor; positivity, hw, ?_⟩
  filter_upwards [h.valid, h.gram, h.aligned, h.small one_pos, h.small (half_pos hc), ht,
    h.weight, eventually_gt_atTop 0] with n hn hg ha hu hd ht' hw' hn'
  intro i hi ω hω
  have hs : 1 ≤ ((reference S m p).law n i).s := by
    rw [root, Real.one_le_sqrt]
    exact_mod_cast S.Jpos n i
  have hd' := (hn i hi).d
  exact (hn i hi).full_diagonal hn' hs hb.le hC he hc hp hw' (ht' i hi ω hω) hω
    (hu i hi) (hd i hi) ((ha i hi ω hω).trans (by linarith)) (hg i hi ω hω)

theorem zero_diagonal {n : ℕ} (r : Row H X W Z n) (g : Grid) (C : ℝ)
    (hτ : r.D.τ = 1 / 2) (i : ℕ) (ω : Space Z n) : (r.split g C).diagonal i ω = 0 := by
  have he (k : Fin n) :
      ‖r.inputs i r.hₙ ω k‖ ^ 2 - ‖r.inputs i ((r.slot i).fit ω) ω k‖ ^ 2 = 0 := by
    have hb (x : H) : Restricted.Binary (1/2) (r.D.score x (ω k).1) :=
      hτ ▸ score_binary r.D x (ω k).1
    simp only [Row.inputs, observed, obs, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      ← sub_mul, Restricted.median (hb _) (hb _), zero_mul]
  change Restricted.empirical (fun k => ‖r.inputs i r.hₙ ω k‖ ^ 2 -
    ‖r.inputs i ((r.slot i).fit ω) ω k‖ ^ 2) / _ = 0
  simp [Restricted.empirical, he]

theorem from_median (h : ∀ᶠ n in atTop, (R n).D.τ = 1/2) : Diagonal S m p R C := by
  refine ⟨0, 1, le_rfl, by norm_num, ?_⟩
  filter_upwards [h] with n hn
  intro i _ ω _
  rw [zero_mul, zero_diagonal _ _ _ hn]

end Array

/-- Inputs to the uniform size theorem are pointwise matrix and empirical
events. For the median the empirical process and bridge conditions drop out. -/
def Prepared (S : RES.Scan ι) (m : ℕ) (p : ℕ → ι) (R : ∀ n, Row H X W Z n) : Prop :=
  ∃ B C w₀ L, Array S m p R B C w₀ L ∧
    (Array.Empirical S m p R ∨ ∀ᶠ n in atTop, (R n).D.τ = 1/2)

theorem Prepared.conditions (h : Prepared S m p R) (tail : Tails b)
    (dobler : Array.Dobler S m p R) :
    Conditions (fun n => (R n).experiment (reference S m p)) (reference S m p) := by
  obtain ⟨_, _, _, _, ha, hx⟩ := h
  exact ha.conditions tail dobler (hx.elim ha.from_empirical Array.from_median)

theorem size_of_empirical [Nonempty ι] (S : RES.Scan ι) (m : ℕ) (R : ∀ n, ι → Row H X W Z n)
    (tail : Tails b)
    (dobler : ∀ p : ℕ → ι, Array.Dobler S m p (fun n => R n (p n)))
    (design : ∀ p : ℕ → ι, Prepared S m p (fun n => R n (p n)))
    {α : ℝ} (hα : 0 < α) :
    limsup (fun n => ⨆ a, ((R n a).experiment (grid S m a)).rejectionProb (grid S m a) n α)
      atTop ≤ α :=
  size_from_finite_bounds (fun n a => (R n a).experiment (grid S m a)) (grid S m)
    (fun p => (design p).conditions tail (dobler p)) hα

end AHT.Size.Scan
