import AHT.Raw.Theorems
import AHT.UpperBound.SelectedPair

/-! Standalone B.13–16 with the original rate, including logarithmic entropy.
The one-sided unordered-pair input suffices for B.16. -/
noncomputable section
namespace AHT.Power.Model
open Real MeasureTheory Filter Blocks Empirical
open scoped RealInnerProductSpace
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Z] {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {H : Classes I} {R : RES.Scan P} {s : Smoothness} {G : RES.Family R
    (fun p => (law p : Measure Z))} {C C₁ c b₀ B : ℝ}
  (M : Model D H G s C C₁ c b₀ B)

theorem selected_pair (U : ℕ → Set I) (hu : ∀ n, (U n).Nonempty)
    (hsub : ∀ n, U n ⊆ H.restricted) {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ht : G.TroppInput) (ho : External.BerryEsseen) :
    ∃ b, R.Adequate b ∧ PairResult M.T M.F H U b c C₁ b₀ α := by
  obtain ⟨b,hb⟩ := R.exists_buffer
  obtain ⟨_,tails⟩ := External.tails Size.GammaLaw.concentration ho
  exact ⟨b,hb,power_selected_pair M.T M.F M.hw M.hc M.hC M.h₁ M.hb M.enough M.approx
    hb ht tails hα hα' U hu hsub⟩

variable [Nonempty X]
  (bo : Empirical.Bousquet Z ℕ)
  (h₁ : ∀ a : ℝ, 1 ≤ a → Empirical.HanOne.{0,0} (1/ratio s) a)
  (h₂ : Empirical.VanDerVaartWellner.{0,0})
  (hgn : ∀ n : ℕ, External.GineNicklUpper (Fin n → Z) ((X × W) × ℝ))

include bo h₁ h₂ hgn in
theorem selected_feasible (ht : G.TroppInput) :
    ∀ᶠ m in atTop, (experiment D H law).high (M.alternative m) M.feasibleEvent :=
  M.feasible_lower ⟨bo,h₁,h₂,⟨2*External.coef,fun n => External.canonical (hgn n)⟩,ht⟩

include bo h₁ h₂ in
theorem selected_linear (hsw : s.w < ratio s) :
    ∀ᶠ m in atTop, (experiment D H law).high (M.alternative m)
      (fun n p => (linearFailure (M.F p) (M.S n p) (M.Y n p).instrument n)ᶜ) := by
  obtain ⟨C',hc',he⟩ := M.entropy
  obtain ⟨D₀,hd,hh⟩ := effective_class s hc' he
  have hg := Selection.grid R s M.hw
  have hlin := adaptive_linear D H (fun p : P => Lp ℝ 2 (law p : Measure Z)) law
    (fun p => D.moment (law p : Measure Z)) M.F s.hw hsw M.hB hd R.hD.le M.hC M.h₁
    M.hc M.hb hh M.S M.hs (fun n _ => R.dimension s n)
    (hg.mono fun _ h _ => ⟨h.1,h.2.le⟩) (fun n p => (M.Y n p).coordinates) bo
    (h₁ _ (le_max_left _ _)) h₂
  filter_upwards [hlin] with m hm ε hε
  filter_upwards [hm ε hε,effective_rate s] with n hn heq
  intro p hp
  change m*s.δ n/c ≤ _ at hp
  rw [heq] at hp
  exact hn p hp

include bo h₁ h₂ hgn in
omit [Nonempty X] in
theorem selected_quadratic (hsw : s.w < ratio s) (m ζ : ℝ) (hζ : 0 < ζ) :
    (experiment D H law).high (M.alternative m)
      (fun n p => canonicalEvent (M.F p) (M.S n p) (M.Y n p).instrument n
        (ζ*(n * s.δ n ^ 2 / √(R.dimension s n)))) := by
  obtain ⟨C',hc',he⟩ := M.entropy
  obtain ⟨D₀,hd,hh⟩ := effective_class s hc' he
  have hg : ∀ᶠ n : ℕ in atTop, rate n (ratio s) s.w ^ (-(1/s.w)) ≤ R.dimension s n ∧
      (R.dimension s n : ℝ) ≤ 2 * rate n (ratio s) s.w ^ (-(1/s.w)) :=
    (Selection.grid R s M.hw).mono fun _ h => ⟨h.1,h.2.le⟩
  have hQ : ∀ᶠ n in atTop, ∀ p, StronglyMeasurable (M.Y n p).instrument ∧
      (∀ y, ‖(M.Y n p).instrument y‖ ≤ max 1 (C*√R.D) * √(R.dimension s n)) ∧
      (∀ v, (∫ z, ⟪v,(M.Y n p).instrument (D.w z)⟫^2 ∂(law p : Measure Z)) = ‖v‖^2) :=
    .of_forall fun n p => ⟨(M.Y n p).instrument_meas,fun y =>
      ((M.Y n p).bound M.hC R.hD.le y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)),(M.Y n p).white⟩
  have hsrc (n : ℕ) (p : P) : Source D (law p : Measure Z) (M.Y n p).instrument
      (max 1 (C*√R.D)) (R.K (R.dimension s n)) :=
    Source.of_frame (M.Y n p).A (M.Y n p).T.meas (M.Y n p).T.bound (M.Y n p).T.white
      (by simpa using (show (1:ℝ) ≤ R.K 1 by exact_mod_cast (R.extra 1 one_pos).le).trans (R.size 1 one_pos))
  have hcan := adaptive_canonical D (experiment D H law) M.F s.hw hsw M.hB hd
    (le_max_left 1 (C*√R.D)) hh M.S M.hs (R.dimension s) hg
    ⟨R.K,R.D,R.hD,R.extra,R.size⟩
    (fun n p => (M.Y n p).instrument) hQ hsrc bo h₁ h₂ (fun n => External.canonical (hgn n))
  intro ε hε
  filter_upwards [hcan (fun n => m*s.δ n/c) ζ hζ ε hε,effective_rate s] with n hn heq
  intro p hp
  rw [heq]
  exact hn p hp

include bo h₁ h₂ hgn in
omit [Nonempty X] in
/-- B.16 before passing to the negative part. On the rough branch the
two-sided bound holds on the selected pair for every law in the model. -/
theorem selected_quadratic_absolute (hsw : s.w < ratio s) (hr : ratio s ≤ 1)
    (ζ ε : ℝ) (hζ : 0 < ζ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p,
      (iid (law p : Measure Z) n).real
        (absoluteEvent (M.F p) (M.S n p) (M.Y n p).instrument n
          (ζ*(n * s.δ n ^ 2 / √(R.dimension s n))))ᶜ ≤ ε := by
  obtain ⟨C',hc',he⟩ := M.entropy
  obtain ⟨D₀,hd,hh⟩ := effective_class s hc' he
  have hg : ∀ᶠ n : ℕ in atTop, rate n (ratio s) s.w ^ (-(1/s.w)) ≤ R.dimension s n ∧
      (R.dimension s n : ℝ) ≤ 2 * rate n (ratio s) s.w ^ (-(1/s.w)) :=
    (Selection.grid R s M.hw).mono fun _ h => ⟨h.1,h.2.le⟩
  let A := powers s.hw hsw
  have hδ (n : ℕ) : A.δ n = rate n (ratio s) s.w := by
    simp only [Parameters.δ,A,powers,one_div,inv_inv]
  have grid : A.grid (R.dimension s) := by
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [hg] with n hn
    rw [hδ,one_mul,mul_one]
    exact hn
  have hq : 1 ≤ A.q := (le_div_iff₀ (ratio_pos s)).mpr (by simpa)
  obtain ⟨D',K,hD,hk,hu⟩ := canonical_uniform D A.hq M.hB hd
    (le_max_left 1 (C*√R.D)) hh bo h₁ h₂ (fun n => External.canonical (hgn n))
  have hcan := rough_absolute_vanish ⟨R.K,R.D,R.hD,R.extra,R.size⟩ hq grid hD
    (le_max_left _ _) hk M.hB hu hε hζ
  filter_upwards [hcan,M.hs,effective_rate s] with n hn hS heq
  intro p
  have h := hn _ (M.F p) _ (hS p).1 (hS p).2 _ (M.Y n p).instrument_meas
    (fun y => ((M.Y n p).bound M.hC R.hD.le y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))) (M.Y n p).white
    (Source.of_frame (M.Y n p).A (M.Y n p).T.meas (M.Y n p).T.bound (M.Y n p).T.white
      (by simpa using (show (1:ℝ) ≤ R.K 1 by exact_mod_cast (R.extra 1 one_pos).le).trans (R.size 1 one_pos)))
  rw [Parameters.value,hδ] at h
  rw [heq]
  exact h

end AHT.Power.Model
