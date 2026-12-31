import AHT.Size.Grid
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Feasible to oracle transfer in Lemma B.10

The vector at observation i is the residual times the whitened instrument.
The random operator D is the difference of the two Gram matrices.
-/

open Filter Real MeasureTheory ProbabilityTheory Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace AHT.Size.Transfer

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def offDiag (v : Fin n → V) (D : V →L[ℝ] V) :=
  (∑ i, ∑ j ∈ univ.erase i, ⟪v i, D (v j)⟫) / n

def avg (v : Fin n → V) := (n : ℝ)⁻¹ • ∑ i, v i

def energy (v : Fin n → V) := ‖∑ i, v i‖ ^ 2 / (n : ℝ)

theorem energy_eq (hn : 0 < n) (v : Fin n → V) : energy v = n * ‖avg v‖ ^ 2 := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [energy, avg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
  field_simp

theorem delete_diag (v : Fin n → V) (D : V →L[ℝ] V) :
    offDiag v D = ⟪∑ i, v i, D (∑ i, v i)⟫ / n - (∑ i, ⟪v i, D (v i)⟫) / n := by
  unfold offDiag
  simp only [sum_erase_eq_sub (mem_univ _), sum_sub_distrib, map_sum, sum_inner, inner_sum, sub_div]
  rw [sum_comm]

theorem delete_diag_mean (hn : 0 < n) (v : Fin n → V) (D : V →L[ℝ] V) :
    offDiag v D = n * ⟪avg v, D (avg v)⟫ - (∑ i, ⟪v i, D (v i)⟫) / n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [delete_diag, avg, map_smul, real_inner_smul_left, real_inner_smul_right]
  field_simp

theorem quad_bound (x : V) {D : V →L[ℝ] V} {d : ℝ} (hD : ‖D‖ ≤ d) :
    |⟪x, D x⟫| ≤ d * ‖x‖ ^ 2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h := (D.le_opNorm x).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg x))
  calc
    _ ≤ ‖x‖ * (d * ‖x‖) := mul_le_mul_of_nonneg_left h (norm_nonneg x)
    _ = _ := by ring

theorem offDiag_bound (hn : 0 < n) {v : Fin n → V} {D : V →L[ℝ] V}
    {d B : ℝ} (hD : ‖D‖ ≤ d) (hb : ∀ i, ‖v i‖ ^ 2 ≤ B) :
    |offDiag v D| ≤ d * (energy v + B) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := (norm_nonneg _).trans hD
  have he : |∑ i, ⟪v i, D (v i)⟫| ≤ n * (d * B) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hk := sum_le_sum (s := univ) fun i _ =>
      (quad_bound _ hD).trans (mul_le_mul_of_nonneg_left (hb i) hd)
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hk
  rw [delete_diag, ← sub_div, abs_div, abs_of_pos h, div_le_iff₀ h]
  refine (abs_sub _ _).trans ((add_le_add (quad_bound _ hD) he).trans (le_of_eq ?_))
  unfold energy
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [MeasurableSpace V] [BorelSpace V] [CompleteSpace V]

/-- Pairwise independence is sufficient for the second moment calculation. -/
theorem expected_energy (hn : 0 < n) (X : Fin n → Ω → V)
    (hi : ∀ i, Integrable (X i) P)
    (hij : ∀ i j, Integrable (fun ω => ⟪X i ω, X j ω⟫) P)
    (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (m : V) (hm : ∀ i, ∫ ω, X i ω ∂P = m)
    (v : ℝ) (hv : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = v) :
    Integrable (fun ω => energy (fun i => X i ω)) P ∧
    (∫ ω, energy (fun i => X i ω) ∂P) = v + ((n : ℝ) - 1) * ‖m‖ ^ 2 := by
  have hs (ω : Ω) : energy (fun i => X i ω) =
      (∑ i, ∑ j, ⟪X i ω, X j ω⟫) / n := by
    rw [energy, ← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  have hrow (i : Fin n) := integrable_finsetSum univ (fun j _ => hij i j)
  simp_rw [hs]
  refine ⟨(integrable_finsetSum univ (fun i _ => hrow i)).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun i _ => hrow i)]
  have hr (i : Fin n) : (∫ ω, ∑ j, ⟪X i ω, X j ω⟫ ∂P) =
      v + ((n : ℝ) - 1) * ‖m‖ ^ 2 := by
    rw [integral_finsetSum _ (fun j _ => hij i j), ← sum_erase_add _ _ (mem_univ i)]
    have hsum : (∑ j ∈ univ.erase i, ∫ ω, ⟪X i ω, X j ω⟫ ∂P) =
        ∑ _j ∈ univ.erase i, ‖m‖ ^ 2 := by
      refine sum_congr rfl ?_
      intro j hj
      have hh := (hind i j (mem_erase.mp hj).1.symm).integral_bilin (𝕜 := ℝ)
        (hi i) (hi j) (innerSL ℝ)
      change (∫ ω, ⟪X i ω, X j ω⟫ ∂P) = ⟪∫ ω, X i ω ∂P, ∫ ω, X j ω ∂P⟫ at hh
      simpa only [hm, real_inner_self_eq_norm_sq] using hh
    rw [hsum, sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
    simp only [real_inner_self_eq_norm_sq, hv, add_comm]
  simp_rw [hr]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]


/-- Local Markov majorant for an individual slot. It is unconditional in
expectation and bounds the error on the event of a small operator norm. -/
def Majorized (P : Measure Ω) (err : Ω → ℝ) (good : Set Ω) (cost : ℝ) : Prop :=
  ∃ f : Ω → ℝ, Integrable f P ∧ (∀ ω, 0 ≤ f ω) ∧
    (∀ ω ∈ good, |err ω| ≤ f ω) ∧ (∫ ω, f ω ∂P) ≤ cost

variable [IsProbabilityMeasure P]

/-- Here w is τ(1−τ), s is √J, and C₀² bounds n‖m‖². -/
theorem majorized (hn : 0 < n) (X : Fin n → Ω → V)
    (hi : ∀ i, Integrable (X i) P)
    (hij : ∀ i j, Integrable (fun ω => ⟪X i ω, X j ω⟫) P)
    (hind : ∀ i j, i ≠ j → IndepFun (X i) (X j) P)
    (m : V) (hm : ∀ i, ∫ ω, X i ω ∂P = m)
    (v : ℝ) (hv : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = v)
    {d B K C₀ s w : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B) (hs : 0 < s) (hw : 0 < w)
    (hk : v ≤ K) (hm' : (n : ℝ) * ‖m‖ ^ 2 ≤ C₀ ^ 2)
    (hb : ∀ ω i, ‖X i ω‖ ^ 2 ≤ B)
    (D : Ω → V →L[ℝ] V) :
    Majorized P (fun ω => offDiag (fun i => X i ω) (D ω) / (w * s))
      {ω | ‖D ω‖ ≤ d} (d / (w * s) * (K + C₀ ^ 2 + B)) := by
  obtain ⟨hInt, hE⟩ := expected_energy hn X hi hij hind m hm v hv
  refine ⟨fun ω => d / (w * s) * (energy (fun i => X i ω) + B),
    (hInt.add (integrable_const B)).const_mul _, ?_, ?_, ?_⟩
  · intro ω
    unfold energy
    positivity
  · intro ω hω
    dsimp only
    rw [abs_div, abs_of_pos (mul_pos hw hs), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (offDiag_bound hn hω (hb ω)) (mul_pos hw hs).le
  · rw [integral_const_mul, integral_add hInt (integrable_const B), hE, integral_const,
      probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖m‖]) (by positivity)

/-- Geometric bound used for the transfer error and the marginal comparison. -/
theorem geometric {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (m : ℕ) :
    (∑ i ∈ range m, q ^ i) ≤ 1 / (1 - q) := by
  rw [geom_sum_eq hq'.ne, ← neg_sub (1 : ℝ) q, div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hq m)) (sub_nonneg.mpr hq'.le)

theorem geometric_reverse {q A : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hA : 0 ≤ A)
    (m : ℕ) {cost : ℕ → ℝ}
    (h : ∀ i ∈ range (m + 1), cost i ≤ A * q ^ (m - i)) :
    (∑ i ∈ range (m + 1), cost i) ≤ A / (1 - q) := by
  refine (sum_le_sum h).trans ?_
  have hs := sum_range_reflect (fun i => q ^ i) (m + 1)
  simp only [Nat.add_sub_cancel] at hs
  rw [← mul_sum, hs]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (geometric hq hq' (m + 1)) hA

/-- Union bound and Markov's inequality with a single joint operator event.
The operator and the observations need not be independent. -/
theorem transfer_tail (s : Finset ℕ) (err : ℕ → Ω → ℝ) (good : ℕ → Set Ω)
    (cost : ℕ → ℝ) (h : ∀ i ∈ s, Majorized P (err i) (good i) (cost i))
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | ∃ i ∈ s, t < |err i ω|} ≤
      (∑ i ∈ s, cost i) / t + P.real {ω | ∃ i ∈ s, ω ∉ good i} := by
  classical
  unfold Majorized at h
  choose! f hf using h
  have hi (i : ℕ) (hi : i ∈ s) := (hf i hi).1
  have hn (i : ℕ) (hi : i ∈ s) := (hf i hi).2.1
  let F := fun ω => ∑ i ∈ s, f i ω
  have hsub : {ω | ∃ i ∈ s, t < |err i ω|} ⊆ {ω | t ≤ F ω} ∪ {ω | ∃ i ∈ s, ω ∉ good i} := by
    rintro ω ⟨i, his, hgt⟩
    by_cases hw : ω ∈ good i
    · have hu := (hf i his).2.2.1 ω hw
      exact Or.inl ((hgt.le.trans hu).trans (single_le_sum (fun j hj => hn j hj ω) his))
    · exact Or.inr ⟨i, his, hw⟩
  have hnn : 0 ≤ᵐ[P] F := Eventually.of_forall (fun ω => sum_nonneg (fun i his => hn i his ω))
  have hm := mul_meas_ge_le_integral_of_nonneg hnn (integrable_finsetSum s hi) t
  refine (measureReal_mono (μ := P) hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add_left ?_ _))
  rw [le_div_iff₀ ht, mul_comm]
  refine hm.trans ?_
  unfold F
  rw [integral_finsetSum s hi]
  exact sum_le_sum (fun i his => (hf i his).2.2.2)

/-- The explicit C/M probability bound in B.10 with positive r = log log n.
The cost envelope A/r is the endpoint estimate from B.1. -/
theorem transfer_rate (m : ℕ) (err : ℕ → Ω → ℝ) (good : ℕ → Set Ω)
    (cost : ℕ → ℝ) (h : ∀ i ∈ range (m + 1), Majorized P (err i) (good i) (cost i))
    {r M q A : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hq : 0 ≤ q) (hq' : q < 1) (hA : 0 ≤ A)
    (hc : ∀ i ∈ range (m + 1), cost i ≤ A / r * q ^ (m - i)) :
    P.real {ω | ∃ i ∈ range (m + 1), M / r < |err i ω|} ≤
      A / (1 - q) / M + P.real {ω | ∃ i ∈ range (m + 1), ω ∉ good i} := by
  refine (transfer_tail _ _ _ _ h (div_pos hM hr)).trans (add_le_add_left ?_ _)
  refine (div_le_div_of_nonneg_right
    (geometric_reverse hq hq' (div_nonneg hA hr.le) m hc) (div_pos hM hr).le).trans (le_of_eq ?_)
  have hp : 0 < 1 - q := sub_pos.mpr hq'
  field_simp

end AHT.Size.Transfer
