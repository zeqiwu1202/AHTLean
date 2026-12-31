import AHT.LowerBound.Interpolation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite laws for the one-sided construction in Lemma A.1. -/
noncomputable section
open Finset MeasureTheory
namespace AHT.LowerBound

/-- A finite set of permitted atoms carries the whole law. -/
def FiniteOn (μ : Measure ℝ) (U : Set ℝ) : Prop :=
  ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ U ∧ μ (↑S : Set ℝ)ᶜ = 0

theorem FiniteOn.ae_mem {μ : Measure ℝ} {U : Set ℝ} (h : FiniteOn μ U) :
    ∀ᵐ x ∂μ, x ∈ U := by
  obtain ⟨S, hs, hz⟩ := h
  have hS : ∀ᵐ x ∂μ, x ∈ (↑S : Set ℝ) := ae_iff.mpr hz
  exact hS.mono fun _ hx => hs hx

theorem FiniteOn.mono {μ : Measure ℝ} {U V : Set ℝ} (h : FiniteOn μ U) (hu : U ⊆ V) :
    FiniteOn μ V := by
  obtain ⟨S, hs, hz⟩ := h
  exact ⟨S, hs.trans hu, hz⟩

/-- Matching raw moments including order zero. -/
def MatchMoments (L : ℕ) (μ ν : Measure ℝ) : Prop :=
  ∀ k : ℕ, k ≤ L → ∫ x, x^k ∂μ = ∫ x, x^k ∂ν

/-- A finite weighted sum of point masses with one distinguished atom. -/
def atomic (s : Finset ℕ) (x w : ℕ → ℝ) (b c : ℝ) : Measure ℝ :=
  ENNReal.ofReal c • Measure.dirac b + ∑ j ∈ s, ENNReal.ofReal (w j) • Measure.dirac (x j)

namespace atomic

variable {s : Finset ℕ} {x w : ℕ → ℝ} {b c : ℝ}

theorem probability (hc : 0 ≤ c) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hm : c + ∑ j ∈ s, w j = 1) : IsProbabilityMeasure (atomic s x w b c) := by
  constructor
  simp only [atomic, Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg hw, ← ENNReal.ofReal_add hc (sum_nonneg hw),
    hm, ENNReal.ofReal_one]

theorem integral (f : ℝ → ℝ) (hc : 0 ≤ c) (hw : ∀ j ∈ s, 0 ≤ w j) :
    ∫ t, f t ∂atomic s x w b c = c * f b + ∑ j ∈ s, w j * f (x j) := by
  have h (y a : ℝ) : Integrable f (ENNReal.ofReal a • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h' : ∀ j ∈ s, Integrable f (ENNReal.ofReal (w j) • Measure.dirac (x j)) :=
    fun j _ => h _ _
  rw [atomic, integral_add_measure (h b c) (integrable_finsetSum_measure.mpr h'),
    integral_finsetSum_measure h', integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal hc, smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi), smul_eq_mul]

theorem finiteOn {U : Set ℝ} (hb : b ∈ U) (hx : ∀ j ∈ s, x j ∈ U) :
    FiniteOn (atomic s x w b c) U := by
  classical
  let S := insert b (s.image x)
  have hbS : b ∈ S := mem_insert_self _ _
  have hxS (j : ℕ) (hj : j ∈ s) : x j ∈ S := mem_insert_of_mem (mem_image_of_mem x hj)
  refine ⟨S, ?_, ?_⟩
  · intro t ht
    rcases mem_insert.mp ht with h | h
    · exact h ▸ hb
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact hx j hj
  · rw [atomic, Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply,
      Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hbS),
      smul_zero, zero_add]
    apply sum_eq_zero
    intro i hi
    rw [Measure.smul_apply, Measure.dirac_apply,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hxS i hi)), smul_zero]

theorem atom_mass (hc : 0 ≤ c) (h : ∀ i ∈ s, x i ≠ b) :
    (atomic s x w b c).real {b} = c := by
  have hz : (∑ i ∈ s, (ENNReal.ofReal (w i) • Measure.dirac (x i)) ({b} : Set ℝ)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem (show x i ∉ ({b} : Set ℝ) from h i hi), smul_zero]
  rw [Measure.real_def, atomic, Measure.add_apply, Measure.finsetSum_apply, hz, add_zero,
    Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul, mul_one,
    ENNReal.toReal_ofReal hc]

end atomic

namespace OneSided

def pos (L j : ℕ) : ℝ := (|weight L j| + weight L j) / 2

def neg (L j : ℕ) : ℝ := (|weight L j| - weight L j) / 2

def total (L : ℕ) : ℝ := ∑ j ∈ range (L+1), pos L j

def nullLaw (L : ℕ) : Measure ℝ :=
  atomic (range (L+1)) (node L) (fun j => pos L j / total L) 0 0

def altLaw (L : ℕ) : Measure ℝ :=
  atomic (range (L+1)) (node L) (fun j => neg L j / total L) (-delta L) (1 / total L)

variable {L : ℕ}

theorem pos_nonneg (L j : ℕ) : 0 ≤ pos L j := by
  unfold pos
  linarith [neg_le_abs (weight L j)]

theorem neg_nonneg (L j : ℕ) : 0 ≤ neg L j := by
  unfold neg
  linarith [le_abs_self (weight L j)]

theorem total_eq (hL : 1 ≤ L) : total L = 1 + ∑ j ∈ range (L+1), neg L j := by
  unfold total pos neg
  rw [← sum_div, ← sum_div, sum_sub_distrib, sum_add_distrib, weight_sum hL]
  ring

theorem total_pos (hL : 1 ≤ L) : 0 < total L := by
  rw [total_eq hL]
  exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => neg_nonneg L j)

theorem total_le (hL : 1 ≤ L) : total L ≤ (1 + Real.cosh 1) / 2 := by
  unfold total pos
  rw [← sum_div, sum_add_distrib, weight_sum hL]
  linarith [weight_variation hL]

theorem null_prob (hL : 1 ≤ L) : IsProbabilityMeasure (nullLaw L) := by
  apply atomic.probability le_rfl (fun j _ => div_nonneg (pos_nonneg L j) (total_pos hL).le)
  rw [zero_add, ← sum_div]
  exact div_self (total_pos hL).ne'

theorem alt_prob (hL : 1 ≤ L) : IsProbabilityMeasure (altLaw L) := by
  apply atomic.probability (one_div_pos.mpr (total_pos hL)).le
    (fun j _ => div_nonneg (neg_nonneg L j) (total_pos hL).le)
  rw [← sum_div, ← add_div, ← total_eq hL, div_self (total_pos hL).ne']

theorem moments (hL : 1 ≤ L) : MatchMoments L (nullLaw L) (altLaw L) := by
  intro k hk
  have hp := (total_pos hL).le
  rw [nullLaw, altLaw, atomic.integral _ le_rfl (fun j _ => div_nonneg (pos_nonneg L j) hp),
    atomic.integral _ (one_div_pos.mpr (total_pos hL)).le
      (fun j _ => div_nonneg (neg_nonneg L j) hp), zero_mul, zero_add]
  rw [← sub_eq_iff_eq_add, ← sum_sub_distrib, ← weight_moment hL hk, mul_sum]
  apply sum_congr rfl
  intro j _
  unfold pos neg
  ring

theorem alt_mass (hL : 1 ≤ L) : 2 / (1 + Real.cosh 1) ≤ (altLaw L).real {-delta L} := by
  have hn (i : ℕ) (_ : i ∈ range (L+1)) : node L i ≠ -delta L := by
    linarith [(node_mem L i).1, delta_pos hL]
  rw [altLaw, atomic.atom_mass (one_div_pos.mpr (total_pos hL)).le hn]
  rw [div_le_div_iff₀ (by linarith [Real.cosh_pos 1]) (total_pos hL)]
  linarith [total_le hL]

end OneSided


open OneSided

/-- Lemma A.1. The atomic laws agree both as raw and as restricted moments. -/
theorem priors (L : ℕ) (hL : 1 ≤ L) :
    ∃ μ₀ μ₁ : Measure ℝ,
      IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ₁ ∧
      FiniteOn μ₀ (Set.Icc 0 1) ∧ FiniteOn μ₁ (Set.Icc 0 1 ∪ {-delta L}) ∧
      FiniteOn μ₀ (Set.Icc (-1) 1) ∧ FiniteOn μ₁ (Set.Icc (-1) 1) ∧
      MatchMoments L μ₀ μ₁ ∧
      (∀ k : ℕ, k ≤ L → ∫ x in Set.Icc (-1) 1, x^k ∂μ₀ =
        ∫ x in Set.Icc (-1) 1, x^k ∂μ₁) ∧
      2 / (1 + Real.cosh 1) ≤ μ₁.real {-delta L} ∧ 1/2 < 2 / (1 + Real.cosh 1) := by
  have hn : FiniteOn (nullLaw L) (Set.Icc 0 1) :=
    atomic.finiteOn ⟨le_rfl, zero_le_one⟩ fun j _ => node_mem L j
  have ha : FiniteOn (altLaw L) (Set.Icc 0 1 ∪ {-delta L}) :=
    atomic.finiteOn (Or.inr rfl) fun j _ => Or.inl (node_mem L j)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Icc (-1) 1 :=
    Set.Icc_subset_Icc (by norm_num) le_rfl
  have hn' := hn.mono hsub
  have ha' : FiniteOn (altLaw L) (Set.Icc (-1) 1) := by
    apply ha.mono
    rintro t (h | h)
    · exact hsub h
    rw [Set.mem_singleton_iff.mp h]
    exact ⟨neg_le_neg (delta_le_one hL), by linarith [delta_pos hL]⟩
  refine ⟨nullLaw L, altLaw L, null_prob hL, alt_prob hL, hn, ha, hn', ha', moments hL,
    ?_, alt_mass hL, half_lt_mass_bound⟩
  intro k hk
  rw [Measure.restrict_eq_self_of_ae_mem hn'.ae_mem, Measure.restrict_eq_self_of_ae_mem ha'.ae_mem]
  exact moments hL k hk

end AHT.LowerBound
