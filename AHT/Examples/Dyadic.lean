import AHT.Examples.Coding

/-! # One-sided dyadic covers of the single-index link -/

open Real Finset AHT.Power
noncomputable section
namespace AHT.Examples.Dyadic

abbrev Half := Set.Icc (1/2:ℝ) 1

variable {P : Type*} {f : P → ℝ → ℝ} {C A γ q ε : ℝ}

def radius (C γ : ℝ) (j : ℕ) := 2 * C * eta j ^ γ

def piece (f : P → ℝ → ℝ) (C γ : ℝ) (j : ℕ) (p : P) (s : Half) :=
  (f p (eta j * s.val) - f p 0) / radius C γ j

def ratio (γ q : ℝ) := (2⁻¹:ℝ) ^ (γ*q)

def Local (f : P → ℝ → ℝ) (C γ A q : ℝ) :=
  ∀ j : ℕ, entropy (Set.range (piece f C γ j)) A q

def AtEndpoint (f : P → ℝ → ℝ) (C γ : ℝ) :=
  ∀ p y, 0 ≤ y → y ≤ 1 → |f p y - f p 0| ≤ C * y^γ

theorem below {y : ℝ} {N : ℕ} (h : eta N < y) (h1 : y ≤ 1) :
    ∃ j : Fin N, ∃ s : Half, y = eta j.val * s.val := by
  induction N with
  | zero => simp only [eta,pow_zero] at h; linarith
  | succ N ih =>
    by_cases hN : eta N < y
    · obtain ⟨j,s,hs⟩ := ih hN
      exact ⟨j.castSucc,s,hs⟩
    rw [eta_succ] at h
    have hp := eta_pos N
    exact ⟨Fin.last N, ⟨y / eta N,(le_div_iff₀ hp).mpr (by linarith),
      (div_le_iff₀ hp).mpr (by linarith)⟩,(mul_div_cancel₀ y hp.ne').symm⟩

theorem shrinks (hc : 0 < C) (hg : 0 < γ) (he : 0 < ε) :
    ∃ N, radius C γ N ≤ ε / 8 := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε/8/(2*C))
    (rpow_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hg)
  refine ⟨n,?_⟩
  rw [radius, eta, ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2⁻¹),
    mul_comm (n:ℝ),rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  exact (lt_div_iff₀' (by positivity)).mp hn |>.le

theorem coeff (hc : 0 < C) (he : 0 < ε) (γ q : ℝ) (j : ℕ) :
    (ε/8/radius C γ j)^(-q) = (16*C)^q * ε^(-q) * ratio γ q ^ j := by
  rw [radius, ← div_mul_eq_div_div, show 8 * (2*C*eta j^γ) = 16*C*eta j^γ by ring]
  unfold ratio eta
  rw [div_rpow he.le (by positivity), div_eq_mul_inv, ← rpow_neg (by positivity),
    neg_neg, mul_rpow (by positivity) (by positivity),
    ← rpow_mul (by positivity : 0 ≤ (2⁻¹:ℝ)^j),
    ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2⁻¹),
    mul_comm (j:ℝ), rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  ring

theorem local_code (hc : 0 < C) (hg : 0 < γ) (ha : 0 ≤ A) (he : 0 < ε)
    (hf : AtEndpoint f C γ) (hl : Local f C γ A q) (j : ℕ) :
    ∃ a : Coding P, a.Small (fun p (s : Half) => f p (eta j * s.val) - f p 0) (ε/8) ∧
      a.cost ≤ A * (16*C)^q * ε^(-q) * ratio γ q ^ j := by
  have hp := eta_pos j
  have hr : 0 < radius C γ j := by unfold radius; positivity
  rw [mul_assoc A, mul_assoc A, ← coeff hc he]
  by_cases h : radius C γ j ≤ ε / 8
  · let a : Coding P := {I := Unit,label := fun _ => ()}
    refine ⟨a,?_,?_⟩
    · intro p p' _ s
      have hy : 0 ≤ s.val := by linarith [s.property.1]
      have hz := mul_le_of_le_one_right hp.le s.property.2
      have hi (k : P) : |f k (eta j * s.val) - f k 0| ≤ C * eta j ^ γ :=
        (hf k _ (mul_nonneg hp.le hy) (hz.trans (eta_le_one _))).trans
          (mul_le_mul_of_nonneg_left
            (rpow_le_rpow (mul_nonneg hp.le hy) hz hg.le) hc.le)
      apply (abs_sub _ _).trans
      unfold radius at h
      linarith [hi p,hi p']
    · simp only [a,Coding.cost,Fintype.card_unit,Nat.cast_one,log_one]
      positivity
  obtain ⟨c,hc'⟩ := hl j (ε/8/radius C γ j) (by positivity)
    ((div_le_one hr).mpr (le_of_not_ge h))
  obtain ⟨a,ha',heq⟩ := Coding.of_cover c
  refine ⟨a,?_,heq.le.trans hc'⟩
  intro p p' h' s
  have h'' := ha' p p' h' s
  rw [piece,piece, ← sub_div, abs_div,abs_of_pos hr] at h''
  exact (div_le_div_iff_of_pos_right hr).mp h''

theorem geometric (hg : 0 < γ) (hq : 0 < q) (N : ℕ) :
    ∑ j : Fin N, ratio γ q ^ j.val ≤ 1 / (1 - ratio γ q) := by
  have h : ratio γ q < 1 := rpow_lt_one (by norm_num) (by norm_num) (mul_pos hg hq)
  have hp : 0 ≤ ratio γ q := by unfold ratio; positivity
  rw [Fin.sum_univ_eq_sum_range (fun j => ratio γ q ^ j),geom_sum_eq h.ne,
    ← neg_div_neg_eq,neg_sub,neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hp _)) (sub_nonneg.mpr h.le)

end AHT.Examples.Dyadic
