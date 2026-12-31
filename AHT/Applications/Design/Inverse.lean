import AHT.Applications.Design.Clearing

/-! Recovery on the entire log-ratio space, continuity of the
inverse, and connected substitution with the outside option. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Logit

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → I → ℝ} {q x y : I → ℝ}


def decode (μ : Measure Ω) (F : Ω → I → ℝ) (v : I → ℝ) :=
  Function.invFun (market μ F) (share v)

theorem decode_share (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : Measurable F)
    (v : I → ℝ) : market μ F (decode μ F v) = share v :=
  Function.invFun_eq (clearing hF (positive _) (sum_lt _))

theorem decode_observed (hF : Measurable F) (v : I → ℝ) (h : market μ F x = share v) :
    decode μ F v = x := inverse μ hF ((decode_share μ hF v).trans h.symm)

theorem share_cont (i : I) : Continuous (fun v => share v i) :=
  (by fun_prop : Continuous (fun v : I → ℝ => exp (v i))).div
    (by unfold scale; fun_prop) (fun _ => (scale_pos _).ne')

theorem decode_cont (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : Measurable F) :
    Continuous (decode μ F) := by
  apply continuous_pi_iff.mpr
  intro i
  apply continuous_iff_continuousAt.mpr
  intro v
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let a := decode μ F v
  let l := fun j => a j-ε/2
  let u := fun j => a j+ε/2
  have hl (j : I) : market μ F l j < share v j := by
    rw [← decode_share μ hF v]
    exact integral_strict (integrable μ hF l j) (integrable μ hF a j)
      (fun ω => stronger (by dsimp only [l]; linarith)
        (fun k => by dsimp only [l]; linarith) (F ω))
  have hu (j : I) : share v j < market μ F u j := by
    rw [← decode_share μ hF v]
    exact integral_strict (integrable μ hF a j) (integrable μ hF u j)
      (fun ω => stronger (by dsimp only [u]; linarith)
        (fun k => by dsimp only [u]; linarith) (F ω))
  have h₁ (j : I) : ∀ᶠ w in 𝓝 v, market μ F l j < share w j :=
    (share_cont j).continuousAt.eventually_const_lt (hl j)
  have h₂ (j : I) : ∀ᶠ w in 𝓝 v, share w j < market μ F u j :=
    (share_cont j).continuousAt.eventually_lt_const (hu j)
  filter_upwards [eventually_all.mpr h₁,eventually_all.mpr h₂] with w hlow hupp
  have h₃ : l ≤ decode μ F w := order hF (by
    rw [decode_share μ hF]
    exact fun j => (hlow j).le)
  have h₄ : decode μ F w ≤ u := order hF (by
    rw [decode_share μ hF]
    exact fun j => (hupp j).le)
  change dist (decode μ F w i) (a i) < ε
  rw [Real.dist_eq,abs_lt]
  have ha : a i - ε/2 ≤ decode μ F w i := h₃ i
  have hb : decode μ F w i ≤ a i + ε/2 := h₄ i
  constructor <;> linarith

theorem sum_mono (hF : Measurable F) (h : x ≤ y) :
    ∑ j, market μ F x j ≤ ∑ j, market μ F y j := by
  let hi (z : I → ℝ) (j : I) := integrable μ hF z j
  unfold market
  rw [← integral_finsetSum _ (fun j _ => hi x j),← integral_finsetSum _ (fun j _ => hi y j)]
  refine integral_mono (integrable_finsetSum _ fun j _ => hi x j)
    (integrable_finsetSum _ fun j _ => hi y j) fun ω => ?_
  have hc := one_div_le_one_div_of_le (scale_pos (x+F ω))
    (scale_mono (add_le_add h (le_refl (F ω))))
  rwa [← outside_formula,← outside_formula,sub_le_sub_iff_left] at hc

theorem decode_own (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : Measurable F)
    {v w : I → ℝ} {i : I} (h : v i < w i) (h' : ∀ j, j ≠ i → v j = w j) :
    decode μ F v i < decode μ F w i ∧
    ∀ j, decode μ F v i - decode μ F v j ≤ decode μ F w i - decode μ F w j := by
  let a := decode μ F v
  let b := decode μ F w
  have hnot : ¬ b ≤ a := by
    intro he
    have hz := sum_mono (μ := μ) hF he
    dsimp only [a,b] at hz
    rw [decode_share μ hF,decode_share μ hF] at hz
    have ht : scale v < scale w := by
      apply add_lt_add_right
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = i
        · subst j; exact (exp_lt_exp.mpr h).le
        rw [h' _ hj]
      exact ⟨i,Finset.mem_univ _,exp_lt_exp.mpr h⟩
    have hi := one_div_lt_one_div_of_lt (scale_pos _) ht
    rw [← outside_formula,← outside_formula] at hi
    linarith
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun j => b j-a j)
    ⟨i,Finset.mem_univ _⟩
  have hm j := hk j (Finset.mem_univ j)
  have hp : a k < b k := by
    by_contra! hn
    exact hnot (fun j => by linarith [hm j])
  have he : k = i := by
    by_contra hn
    have hj : market μ F a k < market μ F b k := integral_strict
      (integrable μ hF a k) (integrable μ hF b k)
      (fun ω => stronger hp hm (F ω))
    dsimp only [a,b] at hj
    rw [decode_share μ hF,decode_share μ hF] at hj
    exact (other_decreases h h' hn).not_gt hj
  subst k
  exact ⟨hp,fun j => by change a i-a j ≤ b i-b j; linarith [hm j]⟩

end AHT.Applications.Design.Logit
