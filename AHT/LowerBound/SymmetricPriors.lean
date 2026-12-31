import AHT.LowerBound.Priors

/-! Symmetric matching laws in Lemma A.2. -/
noncomputable section
open MeasureTheory Filter Polynomial
open scoped Topology

namespace AHT.LowerBound

theorem FiniteOn.integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {U : Set ℝ}
    (h : FiniteOn μ U) (f : ℝ → ℝ) : Integrable f μ := by
  obtain ⟨S, _, hz⟩ := h
  have hS : ∀ᵐ x ∂μ, x ∈ (↑S : Set ℝ) := ae_iff.mpr hz
  have hi : Integrable f (μ.restrict (↑S : Set ℝ)) := IntegrableOn.finset
  rw [Measure.restrict_eq_self_of_ae_mem hS] at hi
  exact hi

/-- The uniform approximation error for the absolute value function on [-1,1]. -/
def bestAbsError (k : ℕ) : ℝ :=
  sInf {e : ℝ | ∃ p : ℝ[X], p.natDegree ≤ k ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, abs (|t| - p.eval t) ≤ e}

def absMoment (μ : Measure ℝ) : ℝ := ∫ t, |t| ∂μ

structure SymmetricLaw (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  support : FiniteOn μ (Set.Icc (-1) 1)
  symmetry : μ.map (fun x => -x) = μ

/-- External input from Cai and Low (2011), doi:10.1214/10-AOS849.
Lemma 1 and §7 give the pair (indices in their order). §3.1 gives the
positive limit of (2k) times the best uniform approximation error. -/
structure CaiLow : Prop where
  pair : ∀ L : ℕ, 0 < L → Even L → ∃ μ₀ μ₁ : Measure ℝ,
    SymmetricLaw μ₀ ∧ SymmetricLaw μ₁ ∧ MatchMoments L μ₀ μ₁ ∧
    absMoment μ₁ - absMoment μ₀ = 2 * bestAbsError L
  bernstein : ∃ β : ℝ, 0 < β ∧
    Tendsto (fun k : ℕ => ((2 * k : ℕ) : ℝ) * bestAbsError (2*k)) atTop (𝓝 β)

/-- Mix half the law with mass one quarter at each of −1 and 1. -/
def endpoints (μ : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/2) • μ +
    (ENNReal.ofReal (1/4) • Measure.dirac (-1) + ENNReal.ofReal (1/4) • Measure.dirac 1)

namespace endpoints
variable {μ ν : Measure ℝ}

theorem probability (h : IsProbabilityMeasure μ) : IsProbabilityMeasure (endpoints μ) := by
  constructor
  simp only [endpoints, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (0 : ℝ) ≤ 1/4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)]
  norm_num

theorem symmetric (h : μ.map (fun x => -x) = μ) :
    (endpoints μ).map (fun x => -x) = endpoints μ := by
  have hm : Measurable (fun t : ℝ => -t) := measurable_id'.neg
  rw [endpoints, Measure.map_add _ _ hm, Measure.map_add _ _ hm, Measure.map_smul,
    Measure.map_smul, Measure.map_smul, Measure.map_dirac, Measure.map_dirac, h, neg_neg]
  rw [add_comm (ENNReal.ofReal (1/4) • Measure.dirac (1 : ℝ))]

theorem support (h : FiniteOn μ (Set.Icc (-1) 1)) :
    FiniteOn (endpoints μ) (Set.Icc (-1) 1) := by
  classical
  obtain ⟨S, hs, hz⟩ := h
  let T := insert (-1 : ℝ) (insert 1 S)
  have h₁ : 1 ∈ T := by simp [T]
  have h₂ : -1 ∈ T := by simp [T]
  have hsub : (↑S : Set ℝ) ⊆ (↑T : Set ℝ) := by
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hz' := measure_mono_null (Set.compl_subset_compl.mpr hsub) hz
  refine ⟨T, ?_, ?_⟩
  · intro t ht
    simp only [T, Finset.mem_coe, Finset.mem_insert] at ht
    rcases ht with rfl | rfl | ht
    · norm_num
    · norm_num
    exact hs ht
  · rw [endpoints, Measure.add_apply, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply, Measure.smul_apply, hz', Measure.dirac_apply, Measure.dirac_apply,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h₁),
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h₂)]
    simp

theorem law (h : SymmetricLaw μ) : SymmetricLaw (endpoints μ) :=
  ⟨probability h.prob, support h.support, symmetric h.symmetry⟩

theorem integral (h : SymmetricLaw μ) (f : ℝ → ℝ) :
    ∫ t, f t ∂endpoints μ = (1/2) * (∫ t, f t ∂μ) + ((1/4)*f (-1) + (1/4)*f 1) := by
  haveI := h.prob
  have hm := (h.support.integrable f).smul_measure (ENNReal.ofReal_ne_top (r := 1/2))
  have hd (y : ℝ) : Integrable f (ENNReal.ofReal (1/4) • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [endpoints, integral_add_measure hm ((hd _).add_measure (hd _)),
    integral_add_measure (hd _) (hd _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/2),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/4)]

theorem preservesMoments {L : ℕ} (hμ : SymmetricLaw μ) (hν : SymmetricLaw ν)
    (hm : MatchMoments L μ ν) : MatchMoments L (endpoints μ) (endpoints ν) := by
  intro k hk
  rw [integral hμ, integral hν, hm k hk]

theorem absolute (h : SymmetricLaw μ) :
    absMoment (endpoints μ) = (1/2) * absMoment μ + 1/2 := by
  rw [absMoment, integral h, absMoment, abs_neg, abs_one]
  ring

theorem half_le (h : SymmetricLaw μ) : 1/2 ≤ absMoment (endpoints μ) := by
  rw [absolute h]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (integral_nonneg fun x => abs_nonneg x))

end endpoints

/-- Lemma A.2. Constants in the two-sided rate do not depend on L.
The paper names the two priors in the reverse order from Cai and Low. -/
theorem symmetric_priors (h : CaiLow) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → Even L →
      ∃ ν₀ ν₁ : Measure ℝ, SymmetricLaw ν₀ ∧ SymmetricLaw ν₁ ∧
        MatchMoments L ν₀ ν₁ ∧ 1/2 ≤ absMoment ν₁ ∧
        c/L ≤ absMoment ν₀ - absMoment ν₁ ∧ absMoment ν₀ - absMoment ν₁ ≤ C/L := by
  obtain ⟨β, hβ, ht⟩ := h.bernstein
  have hl := (tendsto_order.mp ht).1 (β/2) (by linarith)
  have hu := (tendsto_order.mp ht).2 (2*β) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.and hu)
  refine ⟨β/2, 2*β, by positivity, by positivity, 2*N + 1, ?_⟩
  intro L hL hev
  have hp : 0 < L := by omega
  obtain ⟨μ₀, μ₁, h₀, h₁, hm, hd⟩ := h.pair L hp hev
  refine ⟨endpoints μ₁, endpoints μ₀, endpoints.law h₁, endpoints.law h₀,
    endpoints.preservesMoments h₁ h₀ (fun k hk => (hm k hk).symm), endpoints.half_le h₀, ?_⟩
  have he : absMoment (endpoints μ₁) - absMoment (endpoints μ₀) = bestAbsError L := by
    rw [endpoints.absolute h₁, endpoints.absolute h₀]
    linarith
  have hp' : (0 : ℝ) < L := by exact_mod_cast hp
  rw [he, div_le_iff₀ hp', le_div_iff₀ hp', mul_comm (bestAbsError L)]
  obtain ⟨k, hk⟩ := hev
  rw [← two_mul] at hk
  have hn := hN k (by omega)
  rw [hk]
  exact ⟨hn.1.le, hn.2.le⟩

end AHT.LowerBound
