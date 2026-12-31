import AHT.Power.Growth
import AHT.Power.CanonicalUniform

/-!
# Polynomial scales on the selected grid

Use v=d_w/p_w, q=d_R/p_R and d=max(q,v/2). Write R=n^(1/(2+d)).
The adaptive rate is at least 1/R and grows no faster than R^(-1+ε)
for every ε>0. Retain the exact iterated logarithm to establish divergence
of nδ²/√J even when its polynomial exponent is zero.
-/

namespace AHT.Power
noncomputable section
open Real Filter Topology

structure Parameters where
  q : ℝ
  v : ℝ
  hq : 0 < q
  hqv : q < v
  hv : v < 4/3

namespace Parameters
variable (P : Parameters)

def d := max P.q (P.v/2)

theorem vpos : 0 < P.v := P.hq.trans P.hqv

theorem qd : P.q ≤ P.d := le_max_left _ _
theorem vd : P.v/2 ≤ P.d := le_max_right _ _
theorem dv : P.d < P.v := max_lt P.hqv (by linarith [P.vpos])

def R : Basis := ⟨2 + P.d,by linarith [P.hq,P.qd]⟩
def δ (n : ℕ) := rate n (1/P.q) (1/P.v)
def grid (J : ℕ → ℕ) :=
  ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in atTop, t * P.δ n ^ (-P.v) ≤ J n ∧
    (J n : ℝ) ≤ (2*t) * P.δ n ^ (-P.v)

def value (J : ℕ → ℕ) (n : ℕ) := (n:ℝ) * P.δ n ^ 2 / √(J n)

theorem inverse : 0 < 1/P.v ∧ 1/P.v < 1/P.q :=
  ⟨one_div_pos.mpr P.vpos,one_div_lt_one_div_of_lt P.hq P.hqv⟩

theorem δ_pos {n : ℕ} (hn : 0 < n) : 0 < P.δ n :=
  (rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) _).trans_le
    (le_trans (le_max_right _ _) (le_max_left _ _))

theorem δ_le {n : ℕ} (hn : 0 < n) : P.δ n ≤ 1 :=
  rate_le_one (by exact_mod_cast (show 1 ≤ n from hn)) P.inverse.1 P.inverse.2

theorem loglog : Tendsto (fun n : ℕ => √(log (log n))) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem rate_eq (n : ℕ) :
    P.δ n = max (max ((√(log (log n)) / n) ^ (1/(2+P.v/2))) ((n:ℝ)^(-1/(2+P.q))))
      ((n:ℝ)^(-1/(1+P.q))) := by
  have hq := P.hq
  have hv := P.vpos
  unfold δ rate
  rw [max_eq_left P.inverse.2.le,
    show 2*(1/P.v)/(4*(1/P.v)+1) = 1/(2+P.v/2) by field_simp; ring,
    show -(1/P.q)/(2*(1/P.q)+1) = -1/(2+P.q) by field_simp,
    show -(1/P.q)/(1/P.q+1) = -1/(1+P.q) by field_simp]

theorem δ_lower : ∀ᶠ n in atTop, (P.R.size n)⁻¹ ≤ P.δ n := by
  filter_upwards [loglog.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n hl hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hv := P.vpos
  rw [rate_eq,Basis.size,← rpow_neg hn'.le,← neg_div]
  refine le_trans ?_ (le_max_left _ _)
  change (n:ℝ)^(-1/(2+max P.q (P.v/2))) ≤ _
  rcases le_total (P.v/2) P.q with h | h
  · rw [max_eq_left h]
    exact le_max_right _ _
  · rw [max_eq_right h,neg_div,rpow_neg hn'.le,← inv_rpow hn'.le]
    refine le_trans ?_ (le_max_left _ _)
    exact rpow_le_rpow (by positivity) (by rw [← one_div]; gcongr) (by positivity)

theorem δ_inverse : Growth P.R 1 (fun n => (P.δ n)⁻¹) := by
  refine (Growth.base P.R 1).mono ?_
  filter_upwards [P.δ_lower,P.R.one] with n hh hn
  have hr := zero_lt_one.trans_le hn
  have hd := (inv_pos.mpr hr).trans_le hh
  rw [rpow_one,abs_of_pos (inv_pos.mpr hd),abs_of_pos hr]
  exact (inv_le_comm₀ hd hr).mpr hh

theorem log_n : Growth P.R 0 (fun n : ℕ => log n) :=
  (Growth.sample P.R).log_of_ge (tendsto_natCast_atTop_atTop.eventually_ge_atTop 1)

theorem δ_upper : Growth P.R (-1) P.δ := by
  have hv := P.vpos
  have hq := P.hq
  have h₀ := (P.log_n.log_of_ge
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1)).root
  have h₁ := (h₀.divide (Growth.inv_sample P.R)).rpow
    (by positivity : (0:ℝ)<1/(2+P.v/2))
  have h₂ := (Growth.inv_sample P.R).rpow (by positivity : (0:ℝ)<1/(2+P.q))
  have h₃ := (Growth.inv_sample P.R).rpow (by positivity : (0:ℝ)<1/(1+P.q))
  have e₁ : (0/2 + -P.R.b)*(1/(2+P.v/2)) ≤ -1 := by
    change (0/2 + -(2+P.d))*(1/(2+P.v/2)) ≤ -1
    field_simp
    linarith [P.vd]
  have e₂ : -P.R.b*(1/(2+P.q)) ≤ -1 := by
    change -(2+P.d)*(1/(2+P.q)) ≤ -1
    field_simp
    linarith [P.qd]
  have e₃ : -P.R.b*(1/(1+P.q)) ≤ -1 := by
    change -(2+P.d)*(1/(1+P.q)) ≤ -1
    field_simp
    linarith [P.qd]
  intro ε hε
  filter_upwards [h₁.weaken e₁ ε hε,h₂.weaken e₂ ε hε,h₃.weaken e₃ ε hε,
    eventually_ge_atTop (1:ℕ)] with n ht hu hv' hn
  rw [abs_of_pos (P.δ_pos hn),P.rate_eq n,neg_div,rpow_neg (Nat.cast_nonneg _),
    ← inv_rpow (Nat.cast_nonneg _),neg_div,rpow_neg (Nat.cast_nonneg _),
    ← inv_rpow (Nat.cast_nonneg _)]
  exact max_le (max_le ((le_abs_self _).trans ht) ((le_abs_self _).trans hu))
    ((le_abs_self _).trans hv')

end Parameters
end
end AHT.Power
