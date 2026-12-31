import AHT.RES.Buffer

/-! From perturbation of singular values to the actual random scan (B.4(ii)).
The rate normalization is shared by all four primitive matrix bounds. -/
noncomputable section
open Filter Real
namespace AHT.RES.Scan
variable {P : Type*} (S : Scan P)

def noise (n i : ℕ) := √((S.J n i : ℝ) * log (S.J n i : ℝ) / n)
def amplified (n i : ℕ) := (S.J n i : ℝ)^S.a * S.noise n i

theorem noise_le (n i : ℕ) : S.noise n i ≤ S.amplified n i := by
  have hx : 1 ≤ (S.J n i : ℝ) := by exact_mod_cast S.Jpos ..
  exact le_mul_of_one_le_left (sqrt_nonneg _) (one_le_rpow hx S.ha)

theorem amplified_le {n : ℕ} (hl : 0 ≤ log (log (n : ℝ))) (i : ℕ) :
    log (log (n : ℝ)) * S.amplified n i ≤ window S.a n (S.J n i) := by
  have hx : 1 ≤ (S.J n i : ℝ) := by exact_mod_cast S.Jpos ..
  have hh : √(S.J n i : ℝ) ≤ (S.J n i : ℝ) := by
    rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  unfold amplified noise window
  rw [mul_div_assoc, sqrt_mul (by positivity)]
  calc
    _ ≤ log (log (n : ℝ)) * ((S.J n i : ℝ)^S.a *
      ((S.J n i : ℝ) * √(log (S.J n i : ℝ) / n))) := by gcongr
    _ = _ := by ring

theorem amplified_small {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, S.amplified n i < ε := by
  filter_upwards [S.uniform_cap, ll_top.eventually (eventually_gt_atTop (S.cap / ε)),
    ll_top.eventually (eventually_gt_atTop 0)] with n hw hl hpos
  intro p i hi
  exact lt_of_mul_lt_mul_left (((S.amplified_le hpos.le i).trans (hw p i hi)).trans_lt
    ((div_lt_iff₀ he).mp hl)) hpos.le

theorem relative_small {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p,
      C * S.noise n i < ε * S.σ p (S.J n i) := by
  filter_upwards [S.amplified_small (div_pos (mul_pos he S.hc) hc)] with n hn
  intro p i hi
  have h := (lt_div_iff₀' hc).mp (hn p i hi)
  have hp : 0 < (S.J n i : ℝ) := by exact_mod_cast S.Jpos ..
  apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hp.le S.a)
  calc
    _ = C * S.amplified n i := by unfold amplified; ring
    _ < ε * S.c := h
    _ ≤ ε * (S.σ p (S.J n i) * (S.J n i : ℝ)^S.a) :=
      mul_le_mul_of_nonneg_left (S.lower p _ (S.Jpos n i)) he.le
    _ = _ := by ring

structure Localized (b n : ℕ) (p : P) (f : ℕ → ℝ) : Prop where
  lo : S.minus b n p ≤ S.cutoff n f
  hi : S.cutoff n f ≤ S.plus n p
  grid : S.slots n f = Finset.range (S.cutoff n f)

variable {S}
theorem Adequate.localization {b : ℕ} (hb : S.Adequate b) {C : ℝ} (hc : 0 < C) :
    ∀ᶠ n in atTop, ∀ p f, (∀ i ≤ S.plus n p,
      |f i - S.σ p (S.J n i)| ≤ C * S.noise n i) → S.Localized b n p f := by
  classical
  filter_upwards [hb.below, S.found, S.large_nat 1, S.minus_order b,
    S.relative_small hc S.hρ] with n hl hfound h1 hm he
  intro p f hf
  have hclose := fun i hi => abs_lt.mp ((hf i hi).trans_lt (he p i hi))
  have hhit := (le_div_iff₀ (S.σpos n p _)).mp (hfound p).hit.2
  have hcand : S.eligible n f (S.plus n p) :=
    ⟨h1 p, (hfound p).fits _ le_rfl, by linarith [(hclose _ le_rfl).2]⟩
  have hex : ∃ i, S.eligible n f i := ⟨_,hcand⟩
  have hcut : S.eligible n f (S.cutoff n f) ∧ S.cutoff n f ≤ S.plus n p := by
    rw [cutoff, dif_pos hex]
    exact ⟨Nat.find_spec hex, Nat.find_min' hex hcand⟩
  refine ⟨?_,hcut.2,?_⟩
  · by_contra! h
    have ht := (div_le_iff₀ (S.σpos n p _)).mp (hl p _ h)
    linarith [(hclose _ hcut.2).1, hcut.1.2.2]
  · exact Finset.filter_true_of_mem fun i hi =>
      (hfound p).fits _ ((Finset.mem_range.mp hi).le.trans hcut.2)

end AHT.RES.Scan
