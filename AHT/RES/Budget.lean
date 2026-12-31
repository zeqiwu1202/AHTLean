import AHT.Covariance.Pair
import AHT.RES.Union

/-! Rates and constants common to every slot and every law in B.4. -/
noncomputable section
open Filter Real AHT.Covariance AHT.Spectral
namespace AHT.RES.Scan
variable {P : Type*} (S : Scan P)

def inflation (D : ℝ) := factor D * (1 + 1/S.c)
def budget (D : ℝ) (n i : ℕ) := S.inflation D * S.amplified n i

theorem inflation_pos {D : ℝ} (hd : 0 < D) : 0 < S.inflation D := by
  have := S.hc
  have := factor_pos hd
  unfold inflation
  positivity

theorem dominates {D : ℝ} (hd : 0 < D) (n i : ℕ) :
    radius n (S.J n i) D ≤ S.budget D n i := by
  have hp := factor_pos hd
  have hc := S.hc
  have hm : factor D ≤ S.inflation D :=
    le_mul_of_one_le_right hp.le (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul hm (S.noise_le n i) (sqrt_nonneg _) (S.inflation_pos hd).le

theorem relative_budget {D : ℝ} (hd : 0 < D) (n i : ℕ) (p : P) :
    radius n (S.J n i) D ≤ S.budget D n i * S.σ p (S.J n i) := by
  have hp := factor_pos hd
  have hc := S.hc
  have hn : 0 ≤ S.noise n i := sqrt_nonneg _
  have h : factor D ≤ S.inflation D * S.c := by
    unfold inflation
    field_simp
    nlinarith
  calc
    _ ≤ S.inflation D * S.c * S.noise n i := mul_le_mul_of_nonneg_right h hn
    _ ≤ S.inflation D * (S.σ p (S.J n i) * (S.J n i : ℝ)^S.a) * S.noise n i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (S.lower p _ (S.Jpos n i)) (S.inflation_pos hd).le) hn
    _ = _ := by unfold budget amplified; ring

theorem budget_small {D ε : ℝ} (hd : 0 < D) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, S.budget D n i < ε := by
  have hp := S.inflation_pos hd
  filter_upwards [S.amplified_small (div_pos he hp)] with n h
  exact fun p i hi => (lt_div_iff₀' hp).mp (h p i hi)

structure Small (D : ℝ) (n i : ℕ) : Prop where
  gram : radius n (S.J n i) D ≤ 1
  singular : 10*S.budget D n i ≤ 1/2
  retained : 30*S.budget D n i ≤ S.c/2
  projector : stabilityConstant S.c * S.budget D n i < 1

theorem small {D : ℝ} (hd : 0 < D) :
    ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, S.Small D n i := by
  have hc := S.hc
  have hk := stabilityConstant_pos hc
  filter_upwards [S.budget_small hd (by norm_num : (0:ℝ)<1/20),
    S.budget_small hd (by positivity : 0 < S.c/60),
    S.budget_small hd (div_pos one_pos hk)] with n h1 h2 h3
  intro p i hi
  exact ⟨(S.dominates hd n i).trans (by linarith [h1 p i hi]),by linarith [h1 p i hi],
    by linarith [h2 p i hi],(lt_div_iff₀' hk).mp (h3 p i hi)⟩

end AHT.RES.Scan
