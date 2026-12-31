import AHT.Power.Canonical

/-!
# Summation of the four canonical increment terms

The terminal entropy condition is checked once. It implies the two
inequalities that remove the second and fourth terms at every level.
The remaining geometric sums are evaluated with the same exponents
as the canonical process proof.
-/

namespace AHT.Power

noncomputable section

variable {D q x C J n t w h : ℝ} {L i : ℕ}

def fourTerms (n J h t : ℝ) :=
  Real.sqrt (h*t) + Real.sqrt h * t / Real.sqrt J +
    t * Real.sqrt t / Real.sqrt n + Real.sqrt J * t^2 / n

theorem four_to_two (hn : 0 < n) (hJ : 0 < J) (hh : 0 < h) (ht : 0 < t)
    (htJ : t ≤ J) (htn : J*t ≤ n) :
    fourTerms n J h t ≤ 2 * (Real.sqrt (h*t) + t * Real.sqrt t / Real.sqrt n) := by
  have h₁ : Real.sqrt h * t / Real.sqrt J ≤ Real.sqrt (h*t) := by
    rw [div_le_iff₀ (by positivity), Real.sqrt_mul hh.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (Real.mul_self_sqrt ht.le).symm.le.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htJ) (by positivity))
  have h₂ : Real.sqrt J * t^2 / n ≤ t * Real.sqrt t / Real.sqrt n := by
    have he : Real.sqrt J * Real.sqrt t ≤ Real.sqrt n := by
      rw [← Real.sqrt_mul hJ.le]
      exact Real.sqrt_le_sqrt htn
    calc
      _ = (t * Real.sqrt t / Real.sqrt n) *
          (Real.sqrt J * Real.sqrt t / Real.sqrt n) := by
        rw [div_mul_div_comm,Real.mul_self_sqrt hn.le]
        congr 1
        rw [show t*Real.sqrt t*(Real.sqrt J*Real.sqrt t) =
          Real.sqrt J*(t*(Real.sqrt t*Real.sqrt t)) by ring,Real.mul_self_sqrt ht.le,sq]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr he)
  unfold fourTerms
  linarith

def edgeCoeff (D q x : ℝ) := 2 * (edgeConstant D q * max 1 x) * 2^q

theorem edgeCoeff_pos (_hD : 0 ≤ D) (hq : 0 < q) (_hx : 0 < x) :
    0 < edgeCoeff D q x := by
  have ht := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hq)
  unfold edgeCoeff edgeConstant
  positivity

theorem edge_charge (D : ℝ) (hq : 0 < q) (x : ℝ) (i : ℕ) :
    edgeTime D q x i ≤ edgeCoeff D q x * eta i ^ (-q) := by
  apply (edgeTime_upper D hq x i).trans
  rw [eta_succ,div_eq_mul_inv (eta i) 2,Real.mul_rpow (eta_pos i).le (by norm_num),
    Real.inv_rpow (by norm_num : (0:ℝ)≤2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    inv_inv,edgeCoeff]
  exact le_of_eq (by ring)

theorem edge_terminal (hD : 0 ≤ D) (hq : 0 < q) (hx : 0 < x) (hL : i ≤ L) :
    edgeTime D q x i ≤ edgeCoeff D q x * eta L ^ (-q) := by
  refine (edge_charge _ hq x i).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (eta_pos L) ?_ (neg_nonpos.mpr hq.le))
    (edgeCoeff_pos hD hq hx).le)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hL

def edgeBound (w q n : ℝ) (i : ℕ) :=
  Real.sqrt w * eta i ^ ((1-q)/2) +
    w * Real.sqrt w / Real.sqrt n * eta i ^ (-(3*q/2))

theorem edge_compress (hn : 0 < n) (hJ : 0 < J) (ht : 0 < t)
    (htJ : t ≤ J) (htn : J*t ≤ n) (hw : 0 < w) (hc : t ≤ w * eta i ^ (-q)) :
    fourTerms n J (eta i) t ≤ 2 * edgeBound w q n i := by
  refine (four_to_two hn hJ (eta_pos i) ht htJ htn).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hc (eta_pos i).le)).trans ?_
    rw [show eta i * (w * eta i ^ (-q)) = w * eta i ^ (1-q) by
      rw [sub_eq_add_neg, Real.rpow_add (eta_pos i),Real.rpow_one]; ring]
    rw [Real.sqrt_mul hw.le, Real.sqrt_eq_rpow (eta i ^ (1-q)),
      ← Real.rpow_mul (eta_pos i).le, mul_one_div]
  · refine (div_le_div_of_nonneg_right (mul_le_mul hc (Real.sqrt_le_sqrt hc)
      (by positivity) (ht.le.trans hc)) (by positivity)).trans ?_
    rw [Real.sqrt_mul hw.le, Real.sqrt_eq_rpow (eta i ^ (-q)),← Real.rpow_mul (eta_pos i).le]
    rw [show -(3*q/2) = -q + -q*(1/2) by ring, Real.rpow_add (eta_pos i)]
    exact le_of_eq (by ring)

theorem eta_series (p : ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, eta i ^ p ≤ sumRate 8 (eta L) p := by
  have hs : ∀ j, scale 8 j = eta j := by intro j; norm_num [scale]
  have ht := scale_sum (by norm_num : (0:ℝ)<8) (eta_pos L)
    (show eta L/2 ≤ scale 8 L by rw [hs]; linarith [eta_pos L]) p
  simp only [hs,Finset.sum_range_succ] at ht
  exact (le_add_of_nonneg_right (Real.rpow_nonneg (eta_pos L).le p)).trans ht

def edgeSum (w q n : ℝ) (L : ℕ) :=
  Real.sqrt w * sumRate 8 (eta L) ((1-q)/2) +
  w * Real.sqrt w / Real.sqrt n * sumRate 8 (eta L) (-(3*q/2))

theorem edge_sum (hn : 0 < n) (hw : 0 < w) (q : ℝ) (L : ℕ) :
    ∑ i ∈ Finset.range L, edgeBound w q n i ≤ edgeSum w q n L := by
  unfold edgeBound
  rw [Finset.sum_add_distrib,← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (eta_series _ L) (by positivity))
    (mul_le_mul_of_nonneg_left (eta_series _ L) (by positivity))

open MeasureTheory
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {H : Set (X → ℝ)}
  (T : Tree H) (P : Measure Ω) [IsFiniteMeasure P] (U : Ω → (X → ℝ) → ℝ)

/-- Reduction from an explicitly stated four-term inequality for any
fixed pair of nearby functions to a single terminal probability. -/
theorem Tree.endpoint_rate {V : ℝ} (hV : 0 ≤ V) (hD : 0 ≤ D) (hq : 0 < q)
    (hx : 0 < x) (hn : 0 < n) (hJ : 0 < J) (hC : 0 ≤ C)
    (h1 : edgeCoeff D q x * eta L ^ (-q) ≤ J)
    (h2 : J * (edgeCoeff D q x * eta L ^ (-q)) ≤ n)
    (ht : ∀ i, Real.log (Fintype.card (T.Node i)) ≤ D * eta i ^ (-q))
    (hi : ∀ f, Integrable (fun ω => (U ω (T.lower 0 f))^2) P)
    (h : ∀ f, ∫ ω, (U ω (T.lower 0 f))^2 ∂P ≤ V)
    (hp : ∀ i < L, ∀ f ∈ T.extended, ∀ g ∈ T.extended, g ≤ f →
      (∀ z, f z - g z ≤ eta i) → ∀ t > 0,
      P.real {ω | C * fourTerms n J (eta i) t < |U ω f - U ω g|} ≤ 2 * Real.exp (1-t)) :
    P.real {ω | ∃ f, x + 2*C*edgeSum (edgeCoeff D q x) q n L < |U ω (T.lower L f)|} ≤
      Real.exp D * (V/x^2) + 2 * Real.exp (-x) := by
  let w := edgeCoeff D q x
  let v := fun i => 2*C*edgeBound w q n i
  have hw : 0 < w := edgeCoeff_pos hD hq hx
  have hs : ∑ i ∈ Finset.range L, v i ≤ 2*C*edgeSum w q n L := by
    unfold v
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (edge_sum hn hw q L) (by positivity)
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (T.endpoint_probability P U hq L v hx hV ht hi h ?_)
  · rintro ω ⟨f,hf⟩
    exact ⟨f,lt_of_le_of_lt (add_le_add_right hs x) hf⟩
  · intro i hi' f
    have hpos := edgeTime_pos D hq x i
    have hle := edge_terminal hD hq hx hi'.le
    have he := edge_compress hn hJ hpos (hle.trans h1)
      ((mul_le_mul_of_nonneg_left hle hJ.le).trans h2) hw (edge_charge D hq x i)
    have hb : C * fourTerms n J (eta i) (edgeTime D q x i) ≤ v i :=
      (mul_le_mul_of_nonneg_left he hC).trans (by unfold v; exact le_of_eq (by ring))
    refine (measureReal_mono ?_ (measure_ne_top P _)).trans
      (hp i hi' _ (T.lower_mem (i+1) f) _ (T.lower_mem i f)
        (T.lower_step i f).1 (T.lower_step i f).2 _ hpos)
    exact fun _ hω => lt_of_le_of_lt hb hω

end
end AHT.Power
