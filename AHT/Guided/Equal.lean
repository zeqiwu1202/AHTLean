import AHT.Guided.EqualGram

/-! Instrument selection in quantile regression. The only tie condition
used is that identical objective functions give identical choices. -/
noncomputable section
open MeasureTheory ContinuousLinearMap AHT.Raw AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
open scoped RealInnerProductSpace
namespace AHT.Guided
variable {Z : Type} [MeasurableSpace Z] {n j k r : ℕ}

variable {P I X W : Type} [MeasurableSpace X] [MeasurableSpace W] {S : Scan P}
  {D : Design I X W Z} {U : System S X W} (q : U.Selection D)
  (f g : ∀ n : ℕ, ℕ → (Fin n → Z) → I) (z : Fin n → Z)

theorem objectives (i : ℕ) (hx : coincides U D z i)
    (hk : Function.Injective (empirical (U.slot D n i).Y (U.slot D n i).Y z)) :
    (U.rule q f).objective i z = (Direct.rule U D g).objective i z ∧
    (U.rule q f).statistic i z = (Direct.rule U D g).statistic i z := by
  constructor
  · funext h
    simp only [Rule.objective,← real_inner_self_eq_norm_sq,real_inner_smul_left,
      real_inner_smul_right,sum_inner,inner_sum,prefix_inner q f g z i hx hk]
  · funext h
    simp only [Rule.statistic,Power.quadratic,Power.off_sum,prefix_inner q f g z i hx hk]

theorem rejection_iff (α : ℝ)
    (hx : ∀ i, coincides U D z i)
    (hk : ∀ i ∈ S.slots n ((U.rule q f).singular n z),
      Function.Injective (empirical (U.slot D n i).Y (U.slot D n i).Y z))
    (ties : ∀ i, (U.rule q f).objective i z = (Direct.rule U D g).objective i z →
      f n i z = g n i z) :
    z ∈ (U.rule q f).rejection α n ↔ z ∈ (Direct.rule U D g).rejection α n := by
  have he (i : ℕ) (hi : i ∈ S.slots n ((U.rule q f).singular n z)) :
      (U.rule q f).statistic i z (f n i z) = (Direct.rule U D g).statistic i z (g n i z) := by
    obtain ⟨a,b⟩ := objectives q f g z i (hx i) (hk i hi)
    rw [b,ties i a]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,lt_of_lt_of_eq h (he i hi)⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,lt_of_lt_of_eq h (he i hi).symm⟩

end AHT.Guided
