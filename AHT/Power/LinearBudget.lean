import AHT.Power.LinearRates

/-!
# Dimension dependent terms in the simultaneous linear bound
-/

namespace AHT.Power.Linear

noncomputable section
open Real

theorem shell_reduction {n J δ q : ℝ} (hn : 1 ≤ n) (hJ : 0 < J) (hd : 0 < δ)
    (hq : 0 < q) (hr : n⁻¹ ≤ δ^(2+q)) :
    (√J/n)^(1/(1+q)) / δ ≤ (√J*δ)^(1/(1+q)) ∧
    log n/(√n*δ) ≤ δ^(q/2)*log n ∧
    √J*(log n)^2/(n*δ) = (√J*δ)*(log n/(√n*δ))^2 := by
  have hn' := zero_lt_one.trans_le hn
  refine ⟨?_,?_,?_⟩
  · rw [div_le_iff₀ hd]
    have h : √J/n ≤ (√J*δ)*δ^(1+q) := by
      rw [mul_assoc,div_eq_mul_inv,show δ*δ^(1+q)=δ^(2+q) by
        rw [show (2:ℝ)+q=1+(1+q) by ring,rpow_add hd 1 (1+q),rpow_one]]
      exact mul_le_mul_of_nonneg_left hr (sqrt_nonneg J)
    refine (rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1/(1+q))).trans_eq ?_
    rw [mul_rpow (by positivity) (by positivity),← rpow_mul hd.le,
      show (1+q)*(1/(1+q))=1 by field_simp,rpow_one]
  · have h := sqrt_le_sqrt hr
    rw [sqrt_inv,sqrt_eq_rpow (δ ^ _),← rpow_mul hd.le,
        show (2+q)*(1/2) = q/2+1 by ring,rpow_add hd,rpow_one] at h
    rw [← div_div,div_le_iff₀ hd,div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left h (log_nonneg hn)]
  · rw [div_pow,mul_pow,sq_sqrt hn'.le]
    field_simp


variable {q L n J δ A : ℝ} (s : Scale q L n J δ)

def base (q L : ℝ) := 1 + (2*L+1) * penalty q

def cost (q L : ℝ) := base q L + 3*(1+√L) * penalty q

def netCost (q L : ℝ) := 2 * (cost q L + √L * √(log 5) + √L * L * log 5)

include s

theorem scalar : Empirical.scalarRate q n J ≤ base q L * δ := by
  have hn := zero_lt_one.trans_le s.hn
  have hL := zero_lt_one.trans_le s.hL
  have hJ := zero_lt_one.trans_le s.hJ
  have hd := s.hd
  have hq := s.hq
  have hθ : 0 ≤ penalty q := sq_nonneg _
  have hu := level_ge s
  unfold Empirical.scalarRate base
  split
  · have h : n^(-1/(1+q)) ≤ δ := by
      rw [neg_div,rpow_neg hn.le,← inv_rpow hn.le]
      refine (rpow_le_rpow (by positivity) s.rate (by positivity : 0 ≤ (1:ℝ)/(1+q))).trans ?_
      rw [← rpow_mul hd.le]
      have he : 1 ≤ (2+q) * (1/(1+q)) := by field_simp; linarith
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hd s.hd' he
    exact h.trans (le_mul_of_one_le_left hd.le (le_add_of_nonneg_right (by positivity)))
  · have hcor : Empirical.correction q n ≤ level n := by
      unfold Empirical.correction
      split
      · unfold level
        linarith [log_nonneg s.hn]
      · exact hu
    have hlog : log (2*J) ≤ (2*L+1) * level n := by
      refine (log_le_log (by positivity) (show 2*J ≤ 2*L*n by
        linarith [dim_sample s])).trans ?_
      rw [log_mul (by positivity) hn.ne']
      have := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*L)
      unfold level at *
      linarith [log_le_self (show 0 ≤ 2*L by positivity),log_nonneg s.hn]
    have hroot : √(log (2*J)) ≤ (2*L+1)*level n := by
      have hh : 1 ≤ (2*L+1)*level n := one_le_mul_of_one_le_of_one_le (by linarith) hu
      exact sqrt_le_iff.mpr ⟨by linarith,hlog.trans (by nlinarith)⟩
    rw [sqrt_div (log_nonneg (by linarith [s.hJ]))]
    calc
      _ ≤ level n * ((2*L+1) * level n / √n) :=
        mul_le_mul hcor (div_le_div_of_nonneg_right hroot (by positivity)) (by positivity)
          (by linarith)
      _ = (2*L+1) * ((level n)^2 / √n) := by ring
      _ ≤ (2*L+1) * (penalty q * δ) :=
        mul_le_mul_of_nonneg_left (level_cost s) (by positivity)
      _ ≤ _ := by linarith

theorem level_budget :
    A > 0 →
    tailBound (A*Empirical.scalarRate q n J) (A/√n) (A*√J/n) (level n)
      + 2*(A/√n+A*√J/n) ≤ A * cost q L * δ := by
  intro hA
  have hn := zero_lt_one.trans_le s.hn
  have hu := level_ge s
  have hv : level n ≤ (level n)^2 := by nlinarith
  have hb : A/√n*√(level n)+2*(A/√n) ≤ 3*A*(penalty q*δ) := by
    have hroot : √(level n) ≤ level n := sqrt_le_iff.mpr ⟨by linarith,hv⟩
    calc
      _ ≤ A/√n * (3*(level n)^2) := by
        linarith only [mul_le_mul_of_nonneg_left (show √(level n)+2 ≤ 3*(level n)^2
          by linarith) (by positivity : 0 ≤ A/√n)]
      _ = 3*A*((level n)^2/√n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (level_cost s) (by positivity)
  have hc : A*√J/n*level n+2*(A*√J/n) ≤ 3*A*√L*(penalty q*δ) := by
    calc
      _ ≤ A*√J/n * (3*(level n)^2) := by
        linarith only [mul_le_mul_of_nonneg_left (show level n+2 ≤ 3*(level n)^2
          by linarith) (by positivity : 0 ≤ A*√J/n)]
      _ = 3*A*(√J/√n)*((level n)^2/√n) := by
        field_simp
        rw [sq_sqrt hn.le]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (root_dimension s) (by positivity))
        (level_cost s) (by positivity) (by positivity)
  have ha := mul_le_mul_of_nonneg_left (scalar s) hA.le
  unfold tailBound cost
  linarith

theorem terminal_budget (hA : 0 < A) :
    2 * tailBound (A*Empirical.scalarRate q n J) (A/√n) (A*√J/n)
      (level n + J * log 5) ≤ A * netCost q L := by
  have hn := zero_lt_one.trans_le s.hn
  have hL := zero_lt_one.trans_le s.hL
  have hd := s.hd
  have hu := zero_le_one.trans (level_ge s)
  have hl : 0 ≤ log 5 := log_nonneg (by norm_num)
  have hJ := zero_le_one.trans s.hJ
  have hroot : √(level n+J*log 5) ≤ √(level n) + √J * √(log 5) := by
    rw [← sqrt_mul hJ, sqrt_le_left (by positivity),add_sq,
      sq_sqrt hu,sq_sqrt (mul_nonneg hJ hl)]
    linarith [show 0 ≤ 2*√(level n)*√(J*log 5) by positivity]
  have hb : A/√n * √(level n + J*log 5) ≤
      A/√n*√(level n) + A * √L * √(log 5) := by
    refine (mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ A/√n)).trans ?_
    have h := mul_le_mul_of_nonneg_right (root_dimension s)
      (show 0 ≤ A*√(log 5) by positivity)
    simp only [div_eq_mul_inv] at h ⊢
    linarith only [h]
  have hc : √J/n * J ≤ √L * L := by
    refine (mul_le_mul (coefficient s) s.dim hJ (by positivity)).trans ?_
    rw [mul_mul_mul_comm,← rpow_add hd,show 4/3+q + -(4/3:ℝ) = q by ring]
    exact mul_le_of_le_one_right (by positivity) (rpow_le_one hd.le s.hd' s.hq.le)
  have hh := mul_le_mul_of_nonneg_right hc (mul_nonneg hA.le hl)
  have hθ : 0 ≤ penalty q := sq_nonneg _
  have hcost : 0 ≤ cost q L := by unfold cost base; positivity
  have hg := (level_budget s hA).trans (mul_le_of_le_one_right (mul_nonneg hA.le hcost) s.hd')
  unfold tailBound at hg
  unfold tailBound netCost
  have hpos : 0 ≤ A/√n+A*√J/n := by positivity
  simp only [div_eq_mul_inv] at hb hh hg hpos ⊢
  linarith only [hb,hh,hg,hpos]

end
end AHT.Power.Linear
