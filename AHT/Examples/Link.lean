import AHT.Examples.Dyadic

/-! # Entropy of the single-index links, including both boundary points -/

open Real Finset AHT.Power
noncomputable section
namespace AHT.Examples.Dyadic

variable {P : Type*} [Nonempty P] {f : P → ℝ → ℝ} {C A γ q ε : ℝ}

def oneSide (A C γ q : ℝ) :=
  (log (2*C / (1/8) + 1) + 1) * (1 + 1/q) + A * (16*C)^q / (1 - ratio γ q)

theorem side (hc : 0 < C) (hg : 0 < γ) (hq : 0 < q) (ha : 0 ≤ A)
    (he : 0 < ε) (h1 : ε ≤ 1) (hf : AtEndpoint f C γ)
    (hb : ∀ p, |f p 0| ≤ C) (hl : Local f C γ A q) :
    ∃ a : Coding P,
      (∀ p p', a.label p = a.label p' → ∀ y, 0 ≤ y → y ≤ 1 →
        |f p y - f p' y| ≤ ε / 4) ∧ a.cost ≤ oneSide A C γ q * ε^(-q) := by
  classical
  obtain ⟨N,hN⟩ := shrinks hc hg he
  choose a hclose hcost using fun i : Fin N => local_code hc hg ha he hf hl i.val
  obtain ⟨b,hb',hcost'⟩ := Coding.grid_power (D := 1/8) (r := 1) hc.le (by norm_num)
    zero_le_one hq (fun p => f p 0) hb he h1
  refine ⟨b.pair (Coding.all a),?_,?_⟩
  · intro p p' h y hy hy'
    obtain ⟨h0,hi⟩ := Coding.pair_eq h
    have he' := hb' p p' h0
    rw [rpow_one] at he'
    have hd : |(f p y - f p 0) - (f p' y - f p' 0)| ≤ ε/8 := by
      by_cases ht : eta N < y
      · obtain ⟨i,s,rfl⟩ := below ht hy'
        exact hclose i p p' (Coding.all_eq hi i) s
      have hh (k : P) : |f k y - f k 0| ≤ C * eta N ^ γ :=
        (hf k y hy hy').trans (mul_le_mul_of_nonneg_left
          (rpow_le_rpow hy (le_of_not_gt ht) hg.le) hc.le)
      apply (abs_sub _ _).trans
      unfold radius at hN
      linarith [hh p,hh p']
    rw [abs_le] at hd he' ⊢
    constructor <;> linarith
  · rw [Coding.pair_cost, Coding.all_cost, oneSide,add_mul]
    apply add_le_add hcost'
    apply (sum_le_sum (s := univ) fun j _ => hcost j).trans
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (geometric hg hq N) (by positivity :
      0 ≤ A * (16*C)^q * ε^(-q))).trans (le_of_eq (by ring))

def Holder (f : P → ℝ → ℝ) (C γ : ℝ) :=
  ∀ p x y, |x| ≤ 1 → |y| ≤ 1 → |f p x - f p y| ≤ C * |x-y|^γ

def along (f : P → ℝ → ℝ) (σ : ℝ) (p : P) (y : ℝ) := f p (σ * (1 - y))

omit [Nonempty P] in
theorem endpoint {σ : ℝ} (hσ : |σ| = 1) (hf : Holder f C γ) :
    AtEndpoint (along f σ) C γ := by
  intro p y hy hy'
  have hs : |σ * (1-y)| ≤ 1 := by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (sub_nonneg.mpr hy')]
    linarith
  have he : |σ * (1-y) - σ| = y := by
    rw [show σ * (1-y) - σ = -(σ*y) by ring,abs_neg,abs_mul,hσ,one_mul,abs_of_nonneg hy]
  have H := hf p _ _ hs hσ.le
  simpa only [along,sub_zero,mul_one,he] using H

theorem link (hc : 0 < C) (hg : 0 < γ) (hq : 0 < q) (ha : 0 ≤ A)
    (he : 0 < ε) (h1 : ε ≤ 1) (hf : Holder f C γ) (hb : ∀ p t, |t| ≤ 1 → |f p t| ≤ C)
    (hl : ∀ σ : ℝ, |σ| = 1 → Local (along f σ) C γ A q) :
    ∃ a : Coding P,
      (∀ p p', a.label p = a.label p' → ∀ t, |t| ≤ 1 →
        |f p t - f p' t| ≤ ε / 4) ∧ a.cost ≤ 2 * oneSide A C γ q * ε^(-q) := by
  have aux (σ : ℝ) (hσ : |σ| = 1) := side hc hg hq ha he h1 (endpoint hσ hf)
    (fun p => by simpa only [along, sub_zero, mul_one] using hb p σ hσ.le) (hl σ hσ)
  obtain ⟨a,ha1,ha2⟩ := aux 1 (by norm_num)
  obtain ⟨b,hb1,hb2⟩ := aux (-1) (by norm_num)
  refine ⟨a.pair b,?_,?_⟩
  · intro p p' h t ht
    rw [abs_le] at ht
    by_cases hs : 0 ≤ t
    · have hh := ha1 p p' (Coding.pair_eq h).1 (1-t) (by linarith) (by linarith)
      simpa only [along,one_mul,sub_sub_cancel] using hh
    have hh := hb1 p p' (Coding.pair_eq h).2 (1+t) (by linarith) (by linarith)
    simpa only [along,show (-1:ℝ)*(1-(1+t)) = t by ring] using hh
  · rw [Coding.pair_cost]
    linarith

end AHT.Examples.Dyadic
