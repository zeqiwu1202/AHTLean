import AHT.Power.CanonicalGrid

/-!
# Rates for the deterministic directions and the coordinate blocks
-/

namespace AHT.Power.Parameters
noncomputable section
open Real Filter Topology Empirical Blocks

/-- The full vector uses tail parameter K(J) even though its projected
coordinates lie in dimension J. The two inequalities are the RES grid bounds. -/
structure InstrumentCount where
  count : ℕ → ℕ
  D : ℝ
  pos : 0 < D
  extra : ∀ j, 0 < j → j < count j
  size : ∀ j, 0 < j → (count j : ℝ) ≤ D * j

def time (n : ℕ) := 3 * log n
def blockTime (_n j : ℕ) := (2*log 5+1)*√j
def endTime (D q : ℝ) (_n L : ℕ) := (D+1) * eta L ^ (-q)

variable {P : Parameters} {J L : ℕ → ℕ} {K C a B : ℝ}

theorem twice_dim (P : Parameters) : 2*P.v < P.R.b := by
  change 2*P.v < 2+P.d
  linarith [P.vd,P.hv]

theorem time_growth (P : Parameters) : Growth P.R 0 time := P.log_n.scale 3

theorem time_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ time n :=
  mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast hn))

theorem time_identity {n : ℕ} (hn : 0 < n) : exp (-time n) = ((n:ℝ)^3)⁻¹ := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [time,exp_neg,show (3:ℝ) * log n = log ((n:ℝ)^3) by rw [log_pow]; norm_num,
    exp_log (by positivity)]

theorem dim_positive {J : ℕ} (hj : 0 < J) : 1 ≤ (width J : ℝ) := by
  exact_mod_cast (show 1 ≤ width J from (width_bound hj).1)

theorem block_nonneg (n J : ℕ) : 0 ≤ blockTime n J := by
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 5)
  unfold blockTime
  positivity

namespace grid

variable (h : P.grid J)
include h

theorem block : Growth P.R (P.v/2) (fun n => width (J n)) := by
  refine (h.upper.root.scale 2).mono ?_
  filter_upwards [h.pos] with n hn
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (width_bound hn).2.2.trans (le_abs_self _)

theorem block_time : Growth P.R (P.v/2) (fun n => blockTime n (J n)) := by
  exact h.upper.root.scale _

theorem count_upper (V : InstrumentCount) :
    Growth P.R P.v (fun n => V.count (J n)) := by
  refine (h.upper.scale V.D).mono ?_
  filter_upwards [h.pos] with n hn
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (V.size _ hn).trans (le_abs_self _)

theorem count_pos (V : InstrumentCount) : ∀ᶠ n in atTop, 1 ≤ V.count (J n) :=
  h.pos.mono fun _ hn => hn.trans (V.extra _ hn).le

theorem scalar_smooth (V : InstrumentCount) (hq : P.q ≤ 1) :
    Growth P.R (-P.R.b/2) (fun n => scalarRate P.q n (V.count (J n))) := by
  have hc : Growth P.R 0 (fun n => correction P.q n) := by
    unfold correction
    by_cases hh : P.q = 1
    · simp only [if_pos hh]
      exact (Growth.fixed _ 1).add P.log_n
    · simp only [if_neg hh]
      exact Growth.fixed _ 1
  have hl := ((h.count_upper V).scale 2).log_of_ge (by
    filter_upwards [h.count_pos V] with n hn
    have hh : 1 ≤ (V.count (J n) : ℝ) := by exact_mod_cast hn
    linarith)
  simp only [scalarRate,if_neg (not_lt.mpr hq)]
  exact (hc.mul (hl.divide (Growth.inv_sample P.R)).root).weaken (by linarith)

theorem scalar_rough (V : InstrumentCount) (hq : 1 ≤ P.q) :
    Growth P.R (3*P.q/2-P.R.b) (fun n => scalarRate P.q n (V.count (J n))) := by
  have hd : P.d = P.q := max_eq_left (by linarith [P.hv])
  have hb : P.R.b = 2+P.q := by change 2+P.d = _; rw [hd]
  rcases hq.eq_or_lt with he | ht
  · exact (h.scalar_smooth V he.ge).weaken (by linarith)
  have hp := P.hq
  have hh := (Growth.inv_sample P.R).rpow (by positivity : (0:ℝ)<1/(1+P.q))
  have he : -P.R.b*(1/(1+P.q)) ≤ 3*P.q/2-P.R.b := by
    rw [hb]
    field_simp
    nlinarith
  refine (hh.weaken he).eq ?_
  filter_upwards with n
  rw [scalarRate,if_pos ht,neg_div,rpow_neg (Nat.cast_nonneg _),inv_rpow (Nat.cast_nonneg _)]

theorem scalar_all (V : InstrumentCount) : Growth P.R ((P.v-P.R.b)/2) (fun n => scalarRate P.q n (V.count (J n))) := by
  rcases le_total P.q 1 with hs | hr
  · exact (h.scalar_smooth V hs).weaken (by linarith [P.vpos])
  · have hb : P.R.b = 2+P.d := rfl
    exact (h.scalar_rough V hr).weaken (by linarith [P.hqv,P.hv,P.qd])

theorem full (V : InstrumentCount) (K C : ℝ) :
    Growth P.R ((P.v+P.R.b)/2)
      (fun n => fullBudget K P.q C n (V.count (J n)) (V.count (J n)+(V.count (J n):ℝ))) := by
  have hu := h.count_upper V
  have ht := hu.add hu
  have h₁ := (ht.divide (Growth.inv_sample P.R)).root
  have h₂ := (hu.root.mul ht).divide (Growth.inv_sample P.R)
  have hh := (h₁.sum h₂ (a := (P.v-P.R.b)/2) (by linarith) (by linarith [P.twice_dim])).add
    (h.scalar_all V)
  exact ((hh.scale (thresholdConstant K P.q C)).mul (Growth.sample P.R)).weaken (by linarith)

end grid
end
end AHT.Power.Parameters
