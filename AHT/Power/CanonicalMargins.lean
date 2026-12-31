import AHT.Power.CanonicalDirections

/-!
# Choice of a terminal exponent and strict margins in both regimes
-/

namespace AHT.Power
noncomputable section
open Real Filter Topology

def Smaller (R : Basis) (q : ℝ) (f : ℕ → ℝ) :=
  ∃ p : ℝ, p < q ∧ Growth R p f

theorem Growth.smaller {R : Basis} {p q : ℝ} {f : ℕ → ℝ}
    (h : Growth R p f) (hp : p < q) : Smaller R q f := ⟨_,hp,h⟩

namespace Smaller
variable {R : Basis} {q : ℝ} {f g : ℕ → ℝ}

theorem add (h : Smaller R q f) (k : Smaller R q g) : Smaller R q (fun n => f n+g n) := by
  obtain ⟨a,ha,hf⟩ := h
  obtain ⟨b,hb,hg⟩ := k
  exact ⟨_,max_lt ha hb,hf.sum hg (le_max_left _ _) (le_max_right _ _)⟩

theorem bounded (h : Smaller R q f) (k : Growth R 0 g) : Smaller R q (fun n => g n*f n) := by
  obtain ⟨a,ha,hf⟩ := h
  exact (k.mul hf).smaller (by linarith)

end Smaller

namespace Parameters

structure Smooth (P : Parameters) (a : ℝ) : Prop where
  positive : 0 < a
  node : a * P.q < P.v
  count : a * P.q + a < P.R.b
  chain : 3/2 * (a*P.q) - P.R.b/2 < P.d-P.v/2

def smooth (P : Parameters) := 1+(P.v-P.d)/2

theorem smooth_choice (P : Parameters) (hq : P.q < 1) : Smooth P P.smooth := by
  let a := 1 + (P.v-P.q)/2
  have hp := P.hq
  have hv := P.hv
  have hl := P.hqv
  have hd := P.qd
  have hb : P.R.b = 2+P.d := rfl
  have ha : 0 < a := by unfold a; linarith
  have h₁ : a < P.v/P.q := by
    rw [lt_div_iff₀ hp]
    unfold a
    nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hq)]
  have h₂ : a < P.R.b/(P.q+1) := by
    rw [lt_div_iff₀ (by positivity)]
    unfold a
    nlinarith [mul_lt_mul_of_pos_right hv hp,sq_nonneg (P.q-1/6)]
  have h₃ : a < (P.d-P.v/2+P.R.b/2)/(3/2*P.q) := by
    rw [lt_div_iff₀ (by positivity)]
    unfold a
    linarith [chain_exponent hp.le hv]
  rw [lt_div_iff₀ hp] at h₁
  rw [lt_div_iff₀ (by positivity)] at h₂ h₃
  have hs : P.smooth ≤ a := by unfold smooth a; linarith
  have ht := mul_le_mul_of_nonneg_right hs hp.le
  exact ⟨by unfold smooth; linarith [P.dv],ht.trans_lt h₁,by linarith,by linarith⟩

def rough (P : Parameters) := 2*(P.v-P.q)

theorem rough_pos (P : Parameters) : 0 < P.rough := by
  unfold rough
  linarith [P.hqv,P.hv]

theorem rough_node (P : Parameters) (hq : 1 ≤ P.q) : P.rough*P.q ≤ 2/3 := by
  unfold rough
  nlinarith [mul_lt_mul_of_pos_right P.hv P.hq]

theorem rough_count (P : Parameters) (hq : 1 ≤ P.q) : P.rough*P.q + P.rough < P.R.b := by
  have ha : P.rough ≤ 2/3 := by unfold rough; linarith [P.hv]
  change _ < 2+P.d
  linarith [P.rough_node hq,P.qd]

variable {P : Parameters} {J L : ℕ → ℕ} {a : ℝ}

theorem Terminal.end_growth (h : Terminal P a L) (D : ℝ) :
    Growth P.R (a*P.q) (fun n => endTime D P.q n (L n)) :=
  h.entropy.scale (D+1)

theorem Terminal.count (h : Terminal P a L) (ha : 0 < a) (D : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hc : a * P.q + a < P.R.b) :
    ∀ᶠ n in atTop, D * eta (L n)^(-P.q) + time n ≤ countRate B * (n * eta (L n)) := by
  have h₁ := (h.entropy.scale D).add (P.time_growth.weaken (mul_pos ha P.hq).le)
  have h₂ : Growth P.R (-P.R.b+a) (fun n => (countRate B * ((n:ℝ)*eta (L n)))⁻¹) := by
    simp only [mul_inv]
    exact ((Growth.inv_sample _).mul h.lower).scale _
  apply h₁.eventually_le h₂ (by linarith)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact mul_pos (countRate_pos hB) (mul_pos (by exact_mod_cast (show 0 < n from hn)) (eta_pos _))

theorem Smooth.feasible (hw : Smooth P a) (h : Terminal P a L) (hj : P.grid J) (D x : ℝ) :
    ∀ᶠ n in atTop, edgeCoeff D P.q x * eta (L n)^(-P.q) ≤ J n ∧
      (J n : ℝ) * (edgeCoeff D P.q x * eta (L n)^(-P.q)) ≤ n := by
  have hh := h.entropy.scale (edgeCoeff D P.q x)
  have h₁ := hh.eventually_le hj.lower (by linarith [hw.node])
    (hj.pos.mono fun _ hJ => by exact_mod_cast (show 0 < _ from hJ))
  have h₂ := (hj.upper.mul hh).eventually_le (Growth.inv_sample P.R)
    (by linarith [hw.node,P.twice_dim])
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 0)
  exact h₁.and h₂

theorem grid.div_vanish {f : ℕ → ℝ} (hj : P.grid J)
    (h : Smaller P.R (P.d-P.v/2) f) :
    Tendsto (fun n => f n / P.value J n) atTop (𝓝 0) := by
  obtain ⟨_,hp,hf⟩ := h
  exact (hf.divide hj.target_inverse).vanish (by linarith)

end Parameters
end
end AHT.Power
