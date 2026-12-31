import AHT.Applications.Design.Logit

/-! The log share coordinates are an exact reparametrization. The
outside good is kept fixed under permutations of the inside goods. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Logit
variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → I → ℝ}

def odds (s : I → ℝ) (i : I) := log (s i / (1-∑ j, s j))

theorem recover {s : I → ℝ} (hs : ∀ i, 0 < s i) (ho : ∑ i, s i < 1) :
    share (odds s) = s := by
  let d := 1-∑ i, s i
  have hd : 0 < d := sub_pos.mpr ho
  have he (i : I) : exp (odds s i) = s i / d := exp_log (div_pos (hs i) hd)
  have h : scale (odds s) = 1/d := by
    unfold scale
    simp only [he,div_eq_mul_inv,← Finset.sum_mul]
    field_simp
    dsimp only [d]
    ring
  funext i
  rw [share,he,h]
  field_simp

theorem other_decreases {x y : I → ℝ} {i j : I} (h : x i < y i)
    (h' : ∀ k, k ≠ i → x k = y k) (hj : j ≠ i) :
    share y j < share x j := by
  have ht : scale x < scale y := by
    unfold scale
    apply add_lt_add_right
    apply Finset.sum_lt_sum
    · intro k _
      by_cases hk : k = i
      · exact (exp_lt_exp.mpr (hk ▸ h)).le
      · rw [h' k hk]
    exact ⟨i,Finset.mem_univ _,exp_lt_exp.mpr h⟩
  rw [share,share,h' j hj]
  exact div_lt_div_of_pos_left (exp_pos _) (scale_pos _) ht

theorem own_increases {x y : I → ℝ} {i : I} (h : x i < y i)
    (h' : ∀ k, k ≠ i → x k = y k) :
    share x i < share y i := by
  have he (k : I) : y k - x k ≤ y i - x i := by
    by_cases hk : k = i
    · rw [hk]
    rw [h' k hk,sub_self]
    exact sub_nonneg.mpr h.le
  simpa using stronger h he 0

theorem relabel (σ : Equiv.Perm I) (v : I → ℝ) : share (v ∘ σ) = share v ∘ σ := by
  have he : scale (v ∘ σ) = scale v := congrArg (1 + ·) (Equiv.sum_comp σ (fun i => exp (v i)))
  funext j
  rw [share,he]
  rfl

theorem relabel_inverse (hF : Measurable F) (σ : Equiv.Perm I) {x y : I → ℝ}
    (he : market μ (fun z => F z ∘ σ) y = market μ F x ∘ σ) :
    y = x ∘ σ := by
  have hm : Measurable (fun z => F z ∘ σ) := measurable_pi_lambda _ fun i =>
    (measurable_pi_apply (σ i)).comp hF
  apply inverse μ hm
  rw [he]
  funext i
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact (congrFun (relabel σ (x+F z)) i).symm

end Logit
end AHT.Applications.Design
