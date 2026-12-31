import AHT.Power.IncrementVariance

/-!
# The canonical process tails for a fixed endpoint and an increment

Both tails use the same published inequality. The four kernel bounds
are derived from the conditional law, instrument envelope and directional
second moments. The normalization and constants remain explicit.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {c G R F ε J t d : ℝ} {n : ℕ}

def kernelCost (c R F J d : ℝ) :=
  2*c/d * (R * Real.sqrt F + Real.sqrt F * Real.sqrt J + R + R^2 / Real.sqrt J)

theorem kernelCost_nonneg (hc : 0 < c) (hr : 0 ≤ R) (hd : 0 < d) (F J : ℝ) :
    0 ≤ kernelCost c R F J d := by unfold kernelCost; positivity

theorem four_normalize (hc : 0 < c) (hr : 0 ≤ R) (hd : 0 < d) (hJ : 0 < J)
    (hF : 0 ≤ F) (hε : 0 ≤ ε) (ht : 0 < t) (n : ℕ) :
    c * (2*R*Real.sqrt (F*ε)*Real.sqrt t + 2*Real.sqrt (F*ε)*t +
      2*R*(t*Real.sqrt t)/Real.sqrt n + 2*R^2*t^2/n) / d ≤
      kernelCost c R F J d * fourTerms n J ε t := by
  let K := R * Real.sqrt F + Real.sqrt F * Real.sqrt J + R + R^2 / Real.sqrt J
  have h₀ : 0 ≤ R * Real.sqrt F := by positivity
  have h₁ : 0 ≤ Real.sqrt F * Real.sqrt J := by positivity
  have h₂ : 0 ≤ R^2 / Real.sqrt J := by positivity
  have hk : R * Real.sqrt F ≤ K ∧ Real.sqrt F * Real.sqrt J ≤ K ∧ R ≤ K ∧
      R^2 / Real.sqrt J ≤ K := by unfold K; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hsum := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right hk.1 (by positivity : 0 ≤ Real.sqrt (ε*t)))
    (mul_le_mul_of_nonneg_right hk.2.1 (by positivity : 0 ≤ Real.sqrt ε*t/Real.sqrt J)))
    (mul_le_mul_of_nonneg_right hk.2.2.1 (by positivity : 0 ≤ t*Real.sqrt t/Real.sqrt n)))
    (mul_le_mul_of_nonneg_right hk.2.2.2 (by positivity : 0 ≤ Real.sqrt J*t^2/n))
  rw [← mul_add K,← mul_add K,← mul_add K] at hsum
  unfold kernelCost
  rw [mul_assoc (2*c/d)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*c/d))
  rw [Real.sqrt_mul hF,Real.sqrt_mul hε]
  have he : Real.sqrt J ≠ 0 := (Real.sqrt_pos_of_pos hJ).ne'
  rw [show Real.sqrt F * Real.sqrt J * (Real.sqrt ε*t/Real.sqrt J) =
      Real.sqrt F * (Real.sqrt ε*t) by field_simp,
    show R^2 / Real.sqrt J * (Real.sqrt J*t^2/n) = R^2*t^2/n by
      rw [← mul_div_assoc,div_mul_eq_mul_div]
      congr 1
      field_simp]
  exact le_of_eq (by ring)

variable {Ω S E X : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure S} [IsProbabilityMeasure ν] {K : Kernel S ℝ} [IsMarkovKernel K]
  {w : S → E} {a : S → X} {Z : Fin n → Ω → S × ℝ}
  {τ : ℝ} {φ ψ : X → ℝ}

omit [MeasurableSpace S] [CompleteSpace E] in
theorem orderedU_eq (x y : S → E) (z : Fin n → S) :
    orderedU (kernelDifference x y) z =
      (quadratic (x ∘ z) - quadratic (y ∘ z)) / n := by
  simp only [orderedU,kernelDifference,quadratic,off_sum,Function.comp_apply,
    Finset.sum_sub_distrib]

theorem GineNickl.bound (external : GineNickl Ω (S × ℝ) c)
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hz : ∀ i, P.map (Z i) = ν ⊗ₘ K) (hn : 2 ≤ n)
    (hR : 0 ≤ R) (hd : 0 < d) (hJ : 0 < J)
    (hF : 0 ≤ F) (hε : 0 ≤ ε) (ht : 0 < t)
    {H : S × ℝ → S × ℝ → ℝ}
    (hK : KernelBounds (ν ⊗ₘ K) H (2*R^2) (2*R)
      (2*R*Real.sqrt (F*ε)) (2*Real.sqrt (F*ε))) :
    P.real {ω | kernelCost c R F J d * fourTerms n J ε t <
      |orderedU H (fun i => Z i ω) / d|} ≤ 2 * Real.exp (1-t) := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (external.2 P _ n hn Z hm hi hz H _ _ _ _ hK t ht)
  intro ω hω
  simp only [Set.mem_setOf_eq,abs_div,abs_of_pos hd] at hω
  exact (div_lt_div_iff_of_pos_right hd).mp
    (lt_of_le_of_lt (four_normalize external.1 hR hd hJ hF hε ht n) hω)

theorem GineNickl.increment {j : ℕ} (e : OrthonormalBasis (Fin j) ℝ E)
    (hsize : Real.sqrt j ≤ G) (hsmall : ε ≤ 1) (external : GineNickl Ω (S × ℝ) c)
    (hw : Instruments ν w) (h : BoundedDensity K F) (hF : 0 ≤ F)
    (hG : 0 ≤ G) (hg : ∀ r, ‖w r‖ ≤ G) (ha : Measurable a)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hz : ∀ i, P.map (Z i) = ν ⊗ₘ K)
    (hn : 2 ≤ n) (hd : 0 < d) (hJ : 0 < (j:ℝ)) (ht : 0 < t)
    (hφ : Measurable φ) (hψ : Measurable ψ)
    (hle : ψ ≤ φ) (hε : 0 ≤ ε) (hb : ∀ z, φ z - ψ z ≤ ε) :
    P.real {ω | kernelCost c (G+1) (incrementFactor F) j d * fourTerms n j ε t <
      |canonical ν K w a τ Z d ω φ - canonical ν K w a τ Z d ω ψ|} ≤
      2 * Real.exp (1-t) := by
  have hk := hw.increment_kernel e hsize hsmall ha h hF hφ hψ hle hε hb hG hg hτ
  have he := external.bound hm hi hz hn (by positivity : 0 < G+1).le hd hJ
    (by unfold incrementFactor; positivity) hε ht hk
  simpa only [orderedU_eq,canonical,Function.comp_def,
    div_div,sub_div] using he

theorem GineNickl.fixed (external : GineNickl Ω (S × ℝ) c)
    (hw : Instruments ν w) (hG : 0 ≤ G) (hg : ∀ r, ‖w r‖ ≤ G)
    (ha : Measurable a) (hτ : τ ∈ Set.Icc (0:ℝ) 1) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hz : ∀ i, P.map (Z i) = ν ⊗ₘ K)
    (hn : 2 ≤ n) (hd : 0 < d) (hJ : 0 < J) (ht : 0 < t)
    (hφ : Measurable φ) :
    P.real {ω | kernelCost c (G+1) 1 J d * fourTerms n J 1 t <
      |canonical ν K w a τ Z d ω φ|} ≤ 2 * Real.exp (1-t) := by
  have hk := hw.fixed_kernel K ha hφ hG hg hτ
  have he := external.bound hm hi hz hn (by positivity : 0 < G+1).le hd hJ
    zero_le_one zero_le_one ht (by simpa using hk :
      KernelBounds (ν ⊗ₘ K) (kernelDifference (centered ν K w a τ φ) 0)
        (2*(G+1)^2) (2*(G+1)) (2*(G+1)*Real.sqrt (1*1)) (2*Real.sqrt (1*1)))
  have hz' (ω : Ω) : quadratic ((0 : S × ℝ → E) ∘ fun i => Z i ω) = 0 := by
    simp [quadratic,off]
  simp_rw [orderedU_eq,hz',sub_zero,div_div] at he
  exact he

end
end AHT.Power
