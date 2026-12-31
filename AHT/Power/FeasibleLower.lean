import AHT.Power.OracleUniform

/-!
# B.14, the feasible lower bound on the actual selected pair

Lemma B.4 gives a common event controlling the matrix coefficient. On
that event transfer the oracle bound, controlling the diagonal by the
whitened dictionary envelope. Both comparisons hold over the full sieve.
-/

namespace AHT.Power
noncomputable section
open Real MeasureTheory Filter Blocks Empirical
open scoped RealInnerProductSpace

universe u
variable {P I X W : Type*} {Z : Type u} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Z] {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {H : Classes I} {R : RES.Scan P} {s : Smoothness} {G : RES.Family R
    (fun p => (law p : Measure Z))} {C C₁ c b₀ B : ℝ}

namespace Model

variable (M : Model D H G s C C₁ c b₀ B)

include M in
theorem matrix_uniform (ext : Inputs D G s) (S : ℕ → Set P) :
    (experiment D H law).high S (fun n p => {z | ‖coefficient (G.sample n p (R.chosen s n) z).Λ -
      Spectral.projector (G.pop n p (R.chosen s n)).A‖ ≤
        G.alignmentConstant * R.amplified n (R.chosen s n)}) := by
  obtain ⟨b,hb⟩ := R.exists_buffer
  intro ε hε
  filter_upwards [G.augmented_matrix_res_projector ext.tropp hb ε hε,
    R.selection_of_law s b M.hw,R.minus_order b] with n hm hs ho
  intro p _
  refine (measureReal_mono (Set.compl_subset_compl.mpr ?_) (measure_ne_top _ _)).trans (hm p)
  intro z hz
  have hi := (hs.lower_grid p).le.trans (ho p).2
  obtain ⟨_,hq⟩ := (show G.MatrixEvent b n p z from hz).aligned _ hi
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans hq

theorem fitted_transfer {A : ℝ} (hA : 0 < A) {m : ℝ}
    (hm : 1+C₁*b₀^(-s.w) ≤ m) :
    ∀ᶠ n in atTop, ∀ p ∈ M.alternative m n, ∀ z ∈ M.meanEvent A n p,
      ‖coefficient (G.sample n p (R.chosen s n) z).Λ -
        Spectral.projector (G.pop n p (R.chosen s n)).A‖ ≤
          G.alignmentConstant * R.amplified n (R.chosen s n) →
      ∀ i ∈ M.S n p, |M.fitted n p z i - oracle D (M.Y n p).instrument z i| ≤
        1/16 * (n*M.size n p i^2 / √(R.dimension s n)) := by
  let a := C₁*b₀^(-s.w)
  have ha : 0 ≤ a := mul_nonneg M.h₁ (rpow_nonneg M.hb.le _)
  let e := tolerance ((1+a)/c+A) A (C*√R.D) D.τ
  have he : 0 < e := tolerance_pos D.level _ _ _
  filter_upwards [M.selected m,M.hs,R.dimension_bounds s M.hw,Selection.target R s M.hw,
    Selection.coefficient_small R s M.hw _ G.constant_pos.le he,eventually_gt_atTop (0:ℕ)]
    with n hsel hs hj ht he' hn
  intro p hp z hz hcoef i hi
  have hd := s.positive hn
  have hj' : 1 ≤ (R.dimension s n:ℝ) := by exact_mod_cast (R.Jpos n (R.chosen s n))
  have hmin : s.δ n ≤ M.size n p i :=
    (le_mul_of_one_le_left hd.le (le_sub_iff_add_le.mpr hm)).trans (hsel p hp i hi)
  have hpop := (M.Y n p).moment_bound (M.F p) M.hC R.hD.le M.h₁ M.hc M.hb hd
    s.wpos hj.1 ((hs p).1 hi)
  have hdev : ‖mean D (M.T.b n p) i z‖ ≤ ‖population D (law p : Measure Z) (M.T.b n p) i‖ +
      A*(s.δ n + √(R.dimension s n/n : ℝ)) := by
    let y := mean D (M.T.b n p) i z
    let x := population D (law p : Measure Z) (M.T.b n p) i
    have hh := norm_add_le x (y-x)
    rw [add_sub_cancel] at hh
    exact hh.trans (add_le_add le_rfl (hz i hi))
  have hmean := mean_control M.hc hA.le ha hmin hdev hpop
  have henv (y : W) : ‖M.T.b n p y‖ ≤ C * √R.D * √(R.dimension s n) := by
    rw [mul_assoc,← sqrt_mul R.hD.le]
    exact (M.T.bound n p y).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (R.few ..)) M.hC)
  have hh := transfer (D := D) (M.Y n p).A hcoef henv z i hn
  have hnonneg := (norm_nonneg _).trans hcoef
  exact hh.trans (transfer_small (by positivity : 0 < (n:ℝ)) hj' hd D.level hmin
    (norm_nonneg _) hmean hnonneg he' ht)

variable [Nonempty X]

theorem feasible_lower (ext : Inputs D G s) :
    ∀ᶠ m in atTop, (experiment D H law).high (M.alternative m) M.feasibleEvent := by
  obtain ⟨A,hA,hmean⟩ := M.mean_uniform ext
  filter_upwards [M.oracle_uniform ext,eventually_ge_atTop (1+C₁*b₀^(-s.w))] with m hor hm
  let problem := experiment D H law
  have hh := problem.high_inter hor
    (problem.high_inter (hmean (M.alternative m)) (M.matrix_uniform ext (M.alternative m)))
  apply problem.high_mono hh
  filter_upwards [M.fitted_transfer hA hm] with n hn
  intro p hp z hz i hi
  have h₁ := hz.1 i hi
  have h₂ := hn p hp z hz.2.1 hz.2.2 i hi
  have h₃ := (neg_le_abs _).trans h₂
  change 1/16 * (n*M.size n p i^2 / √(R.dimension s n)) ≤ M.fitted n p z i
  linarith only [h₁,h₃]

end Model
end
end AHT.Power
