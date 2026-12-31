import AHT.Size.ThresholdIdentity

/-! # Simultaneous empirical inequalities at one slot using Lemma B.7 -/

open MeasureTheory Real Filter
noncomputable section
namespace AHT.Size.Threshold
open Coupling

variable {H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {n i : ℕ} {r : Row H X W Z n} {g : Grid} {B C q D A F : ℝ} {T T₀ : Set H}

def ready (n : ℕ) :=
  ∀ q L D s : ℝ, 0 ≤ q → q ≤ 4/3 → 1 ≤ L → L ≤ n →
    1 ≤ D → 0 < s → L ≤ D * s^2 → s^2 ≤ √(n : ℝ) →
    Net.fluctuation n L (L + s ^ 2) + Empirical.vectorRate q n L ≤
      (factor D + 1) * Row.rate n s

def cost (D A : ℝ) := 30 * A * (factor D + 1)

theorem cost_nonneg (hD : 1 ≤ D) (hA : 0 ≤ A) : 0 ≤ cost D A := by
  have hD' := zero_le_one.trans hD
  unfold cost factor
  positivity

def bad (r : Row H X W Z n) (T : Set H) (s K : ℝ) {L : ℕ} (Q : Z → Coords L) :=
  {ω : Space Z n | ∃ h ∈ T, K * Row.rate n s <
    ‖Empirical.vectorDev r.D r.P Q (original ω) h‖}

theorem preimage (P : Measure Z) [IsProbabilityMeasure P] (e : Set (Fin n → Z)) :
    (extension P n).real (original ⁻¹' e) ≤ (Empirical.iid P n).real e := by
  have hx := Measure.le_map_apply (μ := extension P n) (preserve P n).measurable.aemeasurable e
  rw [(preserve P n).map_eq] at hx
  exact ENNReal.toReal_mono (measure_ne_top _ _) hx

/-- Both normalizations use part (ii) of the same threshold inequality. -/
theorem tail (hr : ready n) (hn : 1 ≤ n) (hD : 1 ≤ D) (ha : 0 ≤ A)
    (hq : 0 ≤ q) (hq' : q ≤ 4/3)
    (ht : Empirical.thresholdResult r.D T₀ q F (√B + B) A)
    (hden : r.D.ConditionalDensity r.P F) (hsub : T ⊆ T₀)
    (hm : Power.PointwiseMeasurable (r.D.score '' T))
    {s : ℝ} (hs : 1 ≤ s) (hj : s^2 ≤ √(n : ℝ))
    {L : ℕ} (hL : 1 ≤ L) (hL' : (L:ℝ) ≤ n) (hu : (L:ℝ) ≤ D*s^2)
    {Q : Z → Coords L} (hQ : StronglyMeasurable[r.D.info] Q)
    (hb : ∀ z, ‖Q z‖ ≤ (√B+B)*√L)
    (hi : ∀ v, (∫ z, (inner ℝ v (Q z))^2 ∂r.P) = ‖v‖^2) :
    (extension r.P n).real (bad r T s (cost D A) Q) ≤ exp (-(s^2)) := by
  have h := (ht r.P hden T hsub hm L hL Q hQ hb hi n hn (s^2) (one_le_pow₀ hs)).2
  refine le_trans ?_ ((preimage r.P _).trans h)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨f, hf, hu'⟩
  refine ⟨f, hf, lt_of_le_of_lt ?_ hu'⟩
  rw [cost, mul_assoc (30 * A)]
  exact mul_le_mul_of_nonneg_left (hr q L D s hq hq' (by exact_mod_cast hL) hL' hD
    (zero_lt_one.trans_le hs) hu hj) (by positivity)

def exceptional (r : Row H X W Z n) (g : Grid) (i : ℕ) (T : Set H) (D A : ℝ) :=
  bad r T (g.law n i).s (cost D A) ((r.slot i).z ∘ r.D.w) ∪
    bad r T (g.law n i).s (cost D A) (r.normalized i)

theorem tail_both (a : r.Valid g i B C) (hr : ready n) (hn : 1 ≤ n) (hD : 1 ≤ D)
    (ha : 0 ≤ A) (hq : 0 ≤ q) (hq' : q ≤ 4/3)
    (ht : Empirical.thresholdResult r.D T₀ q F (√B + B) A)
    (hden : r.D.ConditionalDensity r.P F) (hsub : T ⊆ T₀)
    (hm : Power.PointwiseMeasurable (r.D.score '' T))
    (hs : 1 ≤ (g.law n i).s) (hj : (g.law n i).s^2 ≤ √(n : ℝ))
    (hK : (g.law n i).s^2 ≤ (r.slot i).K)
    (hK' : ((r.slot i).K : ℝ) ≤ n) (hu : ((r.slot i).K : ℝ) ≤ D * (g.law n i).s^2) :
    (extension r.P n).real (exceptional r g i T D A) ≤ 2 * exp (-((g.law n i).s^2)) := by
  have hl := (one_le_pow₀ hs).trans hK
  rw [two_mul]
  refine (measureReal_union_le _ _).trans (add_le_add
    (tail hr hn hD ha hq hq' ht hden hsub hm hs hj (by exact_mod_cast hl)
      hK' hu a.whitened.info.stronglyMeasurable (a.basis_bound hK) a.whitened.direction_sq_eq)
    (tail hr hn hD ha hq hq' ht hden hsub hm hs hj le_rfl (by exact_mod_cast hn)
      ?_ (r.meas_normalized i) ?_ a.normalized_iso))
  · rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hs)
  · intro z
    rw [Nat.cast_one, sqrt_one, mul_one]
    exact (a.normalized_bound _).trans (le_add_of_nonneg_left (sqrt_nonneg _))

theorem errors (a : r.Valid g i B C) (hn : 1 ≤ n)
    {ω : Space Z n} (hω : ω ∉ exceptional r g i T D A)
    (hcomp : r.hₙ ∈ T) (hfit : (r.slot i).fit ω ∈ T)
    {E c w : ℝ} (he : cost D A ≤ E) (hb : cost D A * B ≤ E)
    (hbridge : c * ‖r.D.moment r.P ((r.slot i).fit ω)‖ ≤
      ‖(r.slot i).A (r.mu i ((r.slot i).fit ω))‖ + E * ((g.law n i).s ^ 2) ^ (-w)) :
    r.Errors g i ω E c w := by
  have hs := (g.law n i).spos
  have hr : 0 ≤ Row.rate n (g.law n i).s := by unfold Row.rate; positivity
  have ht (h : H) (hh : h = r.hₙ ∨ h = (r.slot i).fit ω) : h ∈ T := by
    rcases hh with rfl|rfl
    · exact hcomp
    · exact hfit
  refine ⟨?_, ?_, hbridge⟩
  · intro h hh
    rw [Row.vector_identity _ _ hn]
    exact le_trans (le_of_not_gt (fun hg => hω (Or.inl ⟨h, ht h hh, hg⟩)))
      (mul_le_mul_of_nonneg_right he hr)
  · intro h hh
    rw [a.scalar_identity hn]
    have hv : ‖Empirical.vectorDev r.D r.P (r.normalized i) (original ω) h‖ ≤
        cost D A * Row.rate n (g.law n i).s :=
      le_of_not_gt fun hg => hω (Or.inr ⟨h, ht h hh, hg⟩)
    refine (mul_le_mul hv a.scale_bounds.2 a.scale_pos.le ((norm_nonneg _).trans hv)).trans ?_
    rw [← mul_assoc, mul_right_comm (cost _ _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hr) (sq_nonneg _)

end AHT.Size.Threshold
