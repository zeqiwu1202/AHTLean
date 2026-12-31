import AHT.Applications.Design.Substitution

/-! Extending the observed mixed shares by the normalized outside
option. Equality of inside shares forces equality of outside shares. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.OwnPrice

variable {I : Type} [Fintype I] [DecidableEq I] {o i : I} {p x : I → ℝ} {m a t : ℝ}


def outside (p : I → ℝ) : Option I → ℝ
  | none => 0
  | some i => p i

omit [DecidableEq I] in
theorem total (p x : I → ℝ) (m : ℝ) :
    ∑ i : Option I, demand m (outside p) (outside x) i = 1 := by
  unfold demand
  rw [← integral_finsetSum _ (fun i _ => int m _ _ i)]
  have h (a : ℝ) : ∑ i, weight (value (outside p) (outside x) a) i = 1 := by
    let v := value (outside p) (outside x) a
    have hm := (exp_pos _).trans_le (bound v none)
    simp only [weight,← Finset.sum_div]
    exact div_self hm.ne'
  simp [h]

omit [DecidableEq I] in
theorem balance (p x : I → ℝ) :
    average (outside p) (outside x) none +
      ∑ i, average (outside p) (outside x) (some i) = 1 := by
  rw [← Fintype.sum_option]
  unfold average
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,total,total]
  norm_num

theorem inside (o : I) (p x : I → ℝ) (i : I) (Δ : ℝ → ℝ) (m : ℝ) :
    demand m (outside p) (outside x) (some i) =
      Logit.market (gaussianReal m Logit.variance) (Logit.term o p 0 Δ) x i := by
  apply integral_congr_ae
  filter_upwards with a
  simp [weight,mass,Fintype.sum_option,value,outside,Logit.share,Logit.scale,Logit.term]

theorem coincide {q y : I → ℝ} {Δ : ℝ → ℝ}
    (h : Logit.mix o p 0 Δ x = Logit.mix o q 0 Δ y) :
    average (outside p) (outside x) = average (outside q) (outside y) := by
  have he (i : I) : average (outside p) (outside x) (some i) =
      average (outside q) (outside y) (some i) := by
    simp only [average,inside o _ _ _ Δ]
    exact congrFun h i
  funext j
  cases j with
  | some i => exact he i
  | none =>
    have hp := balance p x
    simp_rw [he] at hp
    exact add_right_cancel (hp.trans (balance q y).symm)

theorem monotone {q y : I → ℝ} {Δ : ℝ → ℝ}
    (hn : Fintype.card I ≤ 25) (hx : feasible p x) (hy : feasible q y)
    (ho : p o ≤ q o) (hp : ∀ i, i ≠ o → p i = q i)
    (he : Logit.mix o p 0 Δ x = Logit.mix o q 0 Δ y) : x o ≤ y o := by
  have hf : feasible (outside p) (outside x) := by
    rintro (_|i)
    · norm_num [outside]
    exact hx i
  have hj : Fintype.card (Option I) ≤ 26 := by simp; omega
  have hd : prices (outside p) (some o) (q o-p o) = outside q := by
    funext j
    cases j with
    | none => simp [prices,outside]
    | some i =>
      by_cases hi : i = o
      · subst i
        simp [prices,outside]
      simp [prices,outside,hi,hp i hi]
  have hend : -3 ≤ outside y (some o) - (outside p (some o)+(q o-p o)) := by
    simp only [outside,add_sub_cancel]
    linarith [(hy o).1]
  exact increase (I := Option I) (o := some o) (x := outside x) (y := outside y)
    (p := outside p) hf hj (sub_nonneg.mpr ho) hend ⟨none,le_rfl⟩ (by rw [hd]; exact coincide he)

end AHT.Applications.Design.OwnPrice
