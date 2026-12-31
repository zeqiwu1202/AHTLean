import AHT.Examples.Link

/-! # Single-index entropy on the full coordinate cube -/

open Real Finset AHT.Power
noncomputable section
namespace AHT.Examples.SingleIndex
open Dyadic

variable {P X : Type*} {n : ℕ} {β : P → Fin n → ℝ} {C A γ q ε : ℝ}

def index (b x : Fin n → ℝ) := ∑ i, b i * x i

def UnitOne (b : Fin n → ℝ) := ∑ i, |b i| = 1

theorem bounded {b x : Fin n → ℝ} (h : UnitOne b) (hx : ∀ i, |x i| ≤ 1) :
    |index b x| ≤ 1 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ h.le
  exact sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx _)

theorem normalized_index {b : Fin n → ℝ} (hb : 0 < ∑ i, |b i|) :
    UnitOne (fun i => b i / ∑ j, |b j|) := by
  simp only [UnitOne,abs_div,abs_of_pos hb]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ hb.ne']

theorem rescale {b : Fin n → ℝ} (hb : 0 < ∑ i, |b i|) (g : ℝ → ℝ) (x : Fin n → ℝ) :
    g (index b x) = g (index (fun i => b i / ∑ j, |b j|) x * ∑ j, |b j|) := by
  rw [index,index,sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hb.ne']

def vertex (b : Fin n → ℝ) (i : Fin n) := if b i < 0 then -1 else (1:ℝ)

theorem vertex_eval (b : Fin n → ℝ) (t : ℝ) :
    index b (fun i => t * vertex b i) = t * ∑ i, |b i| := by
  rw [index,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold vertex
  split
  · next h => rw [abs_of_neg h]; ring
  · next h => rw [abs_of_nonneg (le_of_not_gt h)]; ring

theorem index_diff {b b' x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1) {w : ℝ}
    (hh : ∀ i, |b i - b' i| ≤ w) : |index b x - index b' x| ≤ n * w := by
  rw [index,index, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin n, w := sum_le_sum fun i _ => by
      rw [← sub_mul,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hx i)).trans (hh i)
    _ = _ := by simp

def spacing (n : ℕ) (C γ : ℝ) := (1 / (4*C))^(γ⁻¹) / n

theorem spacing_small (hn : 0 < n) (hc : 0 < C) (hg : 0 < γ) (he : 0 < ε) :
    C * ((n:ℝ) * (spacing n C γ * ε^(γ⁻¹))) ^ γ = ε / 4 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [spacing, ← mul_assoc,mul_div_cancel₀ _ hn'.ne', mul_rpow (by positivity) (by positivity),
    rpow_inv_rpow (by positivity) hg.ne', rpow_inv_rpow he.le hg.ne']
  field_simp

def directionCost (n : ℕ) (C γ q : ℝ) :=
  n * ((log (2 * 1 / spacing n C γ + 1) + γ⁻¹) * (1 + 1/q))

variable [Nonempty P]

theorem directions (hn : 0 < n) (hc : 0 < C) (hg : 0 < γ) (hq : 0 < q)
    (he : 0 < ε) (h1 : ε ≤ 1) (hb : ∀ p, UnitOne (β p)) :
    ∃ a : Coding P, (∀ p p', a.label p = a.label p' → ∀ x, (∀ i, |x i| ≤ 1) →
      C * |index (β p) x - index (β p') x|^γ ≤ ε/4) ∧
      a.cost ≤ directionCost n C γ q * ε^(-q) := by
  have hβ (i : Fin n) (p : P) : |β p i| ≤ 1 :=
    (single_le_sum (f := fun j => |β p j|) (fun _ _ => abs_nonneg _)
      (mem_univ i)).trans (hb p).le
  have hd : 0 < spacing n C γ := by unfold spacing; positivity
  choose a ha hcost using fun i => Coding.grid_power zero_le_one hd
    (inv_nonneg.mpr hg.le) hq (fun p => β p i) (hβ i) he h1
  refine ⟨Coding.all a,?_,?_⟩
  · intro p p' h x hx
    have hi := index_diff hx (fun i => ha i p p' (Coding.all_eq h i))
    exact (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (abs_nonneg _) hi hg.le) hc.le).trans (spacing_small hn hc hg he).le
  rw [Coding.all_cost]
  apply (sum_le_sum (s := univ) fun i _ => hcost i).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,directionCost,mul_assoc]
  exact le_rfl

theorem entropy_index [MeasurableSpace X] {x : X → Fin n → ℝ} {f : P → ℝ → ℝ}
    (hn : 0 < n) (hc : 0 < C) (hg : 0 < γ) (hq : 0 < q) (ha : 0 ≤ A)
    (hb : ∀ p, UnitOne (β p)) (hx : ∀ z i, |x z i| ≤ 1)
    (hf : Holder f C γ) (hF : ∀ p t, |t| ≤ 1 → |f p t| ≤ C)
    (hl : ∀ σ : ℝ, |σ| = 1 → Local (along f σ) C γ A q)
    (hm : ∀ p, Measurable (fun z => f p (index (β p) (x z)))) :
    entropy (Set.range fun p z => f p (index (β p) (x z)))
      (directionCost n C γ q + 2 * oneSide A C γ q) q := by
  intro ε he h1
  obtain ⟨a,ha1,ha2⟩ := directions hn hc hg hq he h1 hb
  obtain ⟨b,hb1,hb2⟩ := link hc hg hq ha he h1 hf hF hl
  have hh : (a.pair b).Small (fun p z => f p (index (β p) (x z))) (ε/2) := by
    intro p p' h z
    obtain ⟨hi,hj⟩ := Coding.pair_eq h
    have h2 := (hf p _ _ (bounded (hb p) (hx z)) (bounded (hb p') (hx z))).trans
      (ha1 p p' hi _ (hx z))
    have h3 := hb1 p p' hj _ (bounded (hb p') (hx z))
    apply (abs_sub_le _ (f p (index (β p') (x z))) _).trans
    linarith
  obtain ⟨c,hc'⟩ := Coding.cover hm he hh
  exact ⟨c,by rw [hc', Coding.pair_cost,add_mul]; exact add_le_add ha2 hb2⟩

end AHT.Examples.SingleIndex
