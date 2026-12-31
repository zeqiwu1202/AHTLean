import AHT.LowerBound.DenseResolution
import AHT.LowerBound.BoundaryLimit

/-! Limit inferior of the dense testing risk in the fixed NPQIV problem. -/
noncomputable section
open MeasureTheory Filter Topology Real
namespace AHT.LowerBound
open Resolution BoundaryFamily

variable {X : Type*} [MeasurableSpace X] {d D n : ℕ} {μ : Measure X}
  {B τ s w η η₀ c cD γ : ℝ}

structure DenseAt (μ : Measure X) [IsProbabilityMeasure μ]
    (C : Classes (Candidates X B)) (regular : ProbabilityMeasure (Model.Obs d X) → Prop)
    (D : ℕ) (τ s w η c cD : ℝ) (n : ℕ) where
  P : Model d (Dense.count D w n) μ
  F : BoundaryFamily P
  fixed_B : P.B = B
  fixed_τ : P.τ = τ
  level : P.ν = attenuation s w (Dense.count D w n)
  height : F.δ = amplitude s η (Dense.count D w n)
  strength : c ≤ P.c * Design.c₀ P.G.bound * cD / (P.V * √8)
  pairs : ℕ
  choices : Dense.Choices F (atBound C fixed_B) regular cD pairs

variable [IsProbabilityMeasure μ]
    (C : Classes (Candidates X B)) (regular : ProbabilityMeasure (Model.Obs d X) → Prop)
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1)

theorem dense_at_tail (hD : 0 < D) (hw : 0 < w) (hs : s ≤ w)
    (hη : 0 < η) (hc : 0 < c) (hγ : γ < 1) (hn : 1 ≤ (n:ℝ))
    (G : DenseAt μ C regular D τ s w η c cD n)
    (he : exp ((tailConstant G.P)^2 * η^4/256) ≤ 1 + ((1-γ)/2)^2) :
    (3+γ)/4 ≤ ((design d X B hτ).problem C regular).randomized n
      (Dense.scale D w c η * denseRate w n) := by
  obtain ⟨P,F,hB,ht,hν,hd,hc',K,H⟩ := G
  subst B τ
  have hz : exp ((tailConstant P)^2 * ((n:ℝ)^2 * (P.ν * F.δ)^4 / Dense.count D w n)) ≤ 1+((1-γ)/2)^2 := by
    rw [hν,hd]
    rw [mul_div_assoc] at he
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Dense.sample_size hD hw hs hn η) (sq_nonneg _))).trans he
  have hr : Dense.scale D w c η * denseRate w n ≤ F.separationRate cD := by
    have hr := Dense.rate_le hD hw hs hn hc hη
    dsimp only at hr
    rw [← hν,← hd] at hr
    have hp : 0 ≤ Dense.scale D w c η * denseRate w n :=
      mul_nonneg (Dense.scale_pos D w hc hη).le (rpow_nonneg (Nat.cast_nonneg n) _)
    unfold BoundaryFamily.separationRate
    rw [H.offset,mul_one]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc' P.ν₀.le) F.δ_pos.le)
    linarith
  rw [show (3+γ)/4 = 1 - (1-γ)/2/2 by ring]
  exact Dense.randomized_bound_tail H (by linarith) hz hr

theorem dense_at (hD : 0 < D) (hw : 0 < w) (hs : s ≤ w)
    (hη : 0 < η) (hc : 0 < c) (hγ : γ < 1) (hn : 1 ≤ (n:ℝ))
    (he : exp (η^4/256) ≤ 1 + ((1-γ)/2)^2)
    (G : DenseAt μ C regular D τ s w η c cD n) :
    (3+γ)/4 ≤ ((design d X B hτ).problem C regular).randomized n
      (Dense.scale D w c η * denseRate w n) := by
  apply dense_at_tail C regular hτ hD hw hs hη hc hγ hn G
  refine (exp_le_exp.mpr ?_).trans he
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (tailConstant_pos G.P).le (by linarith [tailConstant_le G.P]))) (by norm_num)

theorem dense_limit_tail {Cₜ : ℝ} (hC : 0 < Cₜ) (hD : 0 < D) (hw : 0 < w) (hs : s ≤ w)
    (hc : 0 < c) (hγ : γ < 1) (hη : 0 < η₀)
    (family : ∀ η, 0 < η → η ≤ η₀ →
      ∀ᶠ n in atTop, ∃ G : DenseAt μ C regular D τ s w η c cD n, tailConstant G.P ≤ Cₜ) :
    ((design d X B hτ).problem C regular).randomBound (denseRate w) γ := by
  let M := (design d X B hτ).problem C regular
  let η := Dense.chosenHeight η₀ ((1-γ)/2) Cₜ
  obtain ⟨hp,hu,he⟩ := Dense.small_amplitude_tail hη (by linarith : 0 < (1-γ)/2) hC
  refine ⟨Dense.scale D w c η, Dense.scale_pos D w hc hp,
    lt_of_lt_of_le (by linarith : γ < (3+γ)/4) (le_liminf_of_le
      (isCoboundedUnder_ge_of_le atTop (fun n =>
        (M.randomized_le_minimax n _).trans (M.minimax_le n _))) ?_)⟩
  filter_upwards [family η hp hu,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 1)] with n hg hn
  obtain ⟨G,hG⟩ := hg
  apply dense_at_tail C regular hτ hD hw hs hp hc hγ hn G
  refine (exp_le_exp.mpr ?_).trans he
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (tailConstant_pos G.P).le hG _) (by positivity)) (by norm_num)

theorem dense_limit (hD : 0 < D) (hw : 0 < w) (hs : s ≤ w)
    (hc : 0 < c) (hγ : γ < 1) (hη : 0 < η₀)
    (family : ∀ η, 0 < η → η ≤ η₀ →
      ∀ᶠ n in atTop, Nonempty (DenseAt μ C regular D τ s w η c cD n)) :
    ((design d X B hτ).problem C regular).randomBound (denseRate w) γ := by
  apply dense_limit_tail (μ := μ) C regular hτ (by norm_num : (0:ℝ) < 1/32) hD hw hs hc hγ hη
  intro η hp hu
  filter_upwards [family η hp hu] with n h
  exact ⟨h.some, tailConstant_le _⟩

end AHT.LowerBound
