import AHT.Size.PairKernel
import Mathlib.Probability.Moments.Variance

/-! # Conditioning the comparison kernel for disjoint or overlapping edges -/

open Filter MeasureTheory Real ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.PairKernel

variable {n : ℕ} {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace Ω] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → Obs V}
  {G δ : ℝ} {m : V} {i j k l : Fin n}

def Bounded (X : Fin n → Ω → Obs V) (F : (Fin n → Obs V) → ℝ) : Prop :=
  Measurable F ∧ ∃ M : ℝ, ∀ ω, |F (Graph.sample X ω)| ≤ M

omit [BorelSpace V] [SecondCountableTopology V] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MeasurableSpace Ω] in
theorem Bounded.mul {F H : (Fin n → Obs V) → ℝ}
    (hf : Bounded X F) (hh : Bounded X H) :
    Bounded X (fun x => F x * H x) := by
  obtain ⟨hm, a, ha⟩ := hf
  obtain ⟨hm', b, hb⟩ := hh
  refine ⟨hm.mul hm', a * b, fun ω => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha ω) (hb ω) (abs_nonneg _) ((abs_nonneg _).trans (ha ω))

namespace Model

omit [IsProbabilityMeasure P] in
theorem bounded_edge (h : Model P X m G δ) (i j : Fin n) : Bounded X (edge i j) :=
  ⟨meas_edge _ _, 2 * G^2, h.K_bound _ _⟩

omit [IsProbabilityMeasure P] in
theorem bounded_single (h : Model P X m G δ) (i : Fin n) : Bounded X (single m i) :=
  ⟨meas_single _, G * ‖m‖, h.R_bound _⟩

omit [BorelSpace V] [SecondCountableTopology V] in
theorem integrable (h : Model P X m G δ) {F : (Fin n → Obs V) → ℝ}
    (hf : Bounded X F) : Integrable (F ∘ Graph.sample X) P := by
  obtain ⟨hm, a, ha⟩ := hf
  exact (integrable_const a).mono'
    (hm.comp (measurable_pi_lambda _ h.meas)).aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact ha ω)

theorem strip (h : Model P X m G δ) (hij : i ≠ j) {F : (Fin n → Obs V) → ℝ}
    (hf : Bounded X F) (hs : ∀ ω u,
      F (Function.update (Graph.sample X ω) j (X j u)) = F (Graph.sample X ω)) :
    (∫ ω, K (X i ω) (X j ω) * F (Graph.sample X ω) ∂P) =
    ∫ ω, R m (X i ω) * F (Graph.sample X ω) ∂P := by
  have hb := (h.bounded_edge i j).mul hf
  have he := Graph.resample h.meas h.indep j _ hb.1 (h.integrable hb)
  simp only [edge, Function.update_of_ne hij, Function.update_self, hs] at he
  simp_rw [integral_mul_const, h.cond_K] at he
  exact he

theorem strip_single (h : Model P X m G δ) (hik : k ≠ i) (hil : l ≠ i) :
    (∫ ω, R m (X i ω) * K (X k ω) (X l ω) ∂P) =
      ‖m‖^2 * (∫ ω, K (X k ω) (X l ω) ∂P) := by
  have hb := (h.bounded_single i).mul (h.bounded_edge k l)
  have he := Graph.resample h.meas h.indep i _ hb.1 (h.integrable hb)
  simp only [edge, single, Function.update_of_ne hik, Function.update_of_ne hil,
    Function.update_self] at he
  have hm : (∫ ω, R m (X i ω) ∂P) = ‖m‖ ^ 2 := by
    simp_rw [R, real_inner_comm m, h.mean, real_inner_self_eq_norm_sq]
  simp_rw [integral_mul_const, hm, integral_const_mul] at he
  exact he

theorem mean_pair (h : Model P X m G δ) (hij : i ≠ j) :
    (∫ ω, K (X i ω) (X j ω) ∂P) = ‖m‖^2 := by
  have hb := h.bounded_edge i j
  have he := Graph.resample h.meas h.indep j _ hb.1 (h.integrable hb)
  simp only [edge, Function.update_of_ne hij, Function.update_self] at he
  simp_rw [h.cond_K, R, Graph.sample, real_inner_comm m, h.mean, real_inner_self_eq_norm_sq] at he
  exact he

theorem disjoint (h : Model P X m G δ) (hij : i ≠ j) (hkl : k ≠ l)
    (hd : ¬Overlap.meet i j k l) :
    (∫ ω, K (X i ω) (X j ω) * K (X k ω) (X l ω) ∂P) = ‖m‖ ^ 4 := by
  unfold Overlap.meet at hd
  have h1 := h.strip hij (h.bounded_edge k l) (by
    intro ω u
    simp only [edge, Function.update_of_ne (by grind : k ≠ j),
      Function.update_of_ne (by grind : l ≠ j)])
  refine h1.trans ?_
  exact (h.strip_single (by grind : k ≠ i) (by grind : l ≠ i)).trans (by rw [h.mean_pair hkl]; ring)

omit [BorelSpace V] [SecondCountableTopology V] in
theorem bounded_lp (h : Model P X m G δ) {F : (Fin n → Obs V) → ℝ}
    (hf : Bounded X F) : MemLp (F ∘ Graph.sample X) 2 P := by
  obtain ⟨hm,a,ha⟩ := hf
  exact (memLp_const a).mono'
    (hm.comp (measurable_pi_lambda _ h.meas)).aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact ha ω)

theorem shared_covariance (h : Model P X m G δ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    covariance (fun ω => K (X i ω) (X j ω)) (fun ω => K (X i ω) (X k ω)) P =
      variance (fun ω => R m (X i ω)) P ∧
    variance (fun ω => R m (X i ω)) P ≤ ‖m‖^2 := by
  have h1 := h.strip hij (h.bounded_edge i k) (by
    intro ω u
    simp only [edge, Function.update_of_ne hij, Function.update_of_ne hjk.symm])
  have h2 := h.strip hik (h.bounded_single i) (by
    intro ω u
    simp only [single, Function.update_of_ne hik])
  have h3 : (∫ ω, K (X i ω) (X j ω) * K (X i ω) (X k ω) ∂P) =
      ∫ ω, R m (X i ω) ^ 2 ∂P := by
    refine h1.trans ?_
    simp only [edge, Graph.sample] at *
    simp_rw [mul_comm (R _ _) (K _ _)]
    simpa only [single, Graph.sample, sq] using h2
  have hR : MemLp (fun ω => R m (X i ω)) 2 P := h.bounded_lp (h.bounded_single i)
  have hmean : (∫ ω, R m (X i ω) ∂P) = ‖m‖^2 := by
    simp_rw [R,real_inner_comm m,h.mean,real_inner_self_eq_norm_sq]
  have h₁ : MemLp (fun ω => K (X i ω) (X j ω)) 2 P := h.bounded_lp (h.bounded_edge i j)
  have h₂ : MemLp (fun ω => K (X i ω) (X k ω)) 2 P := h.bounded_lp (h.bounded_edge i k)
  constructor
  · rw [covariance_eq_sub h₁ h₂, variance_eq_sub hR]
    change (∫ ω, K (X i ω) (X j ω) * K (X i ω) (X k ω) ∂P) -
        (∫ ω, K (X i ω) (X j ω) ∂P) * (∫ ω, K (X i ω) (X k ω) ∂P) =
      (∫ ω, R m (X i ω)^2 ∂P) - (∫ ω, R m (X i ω) ∂P)^2
    rw [h3,h.mean_pair hij,h.mean_pair hik,hmean,sq (‖m‖^2)]
  refine (variance_le_expectation_sq hR.aestronglyMeasurable).trans ?_
  rw [← h.iso i m]
  have hm := (stronglyMeasurable_const (b := m)).inner (𝕜 := ℝ)
    (h.meas i).fst.stronglyMeasurable
  have hi : Integrable (fun ω => ⟪m,(X i ω).1⟫ ^ 2) P := by
    refine (integrable_const ((‖m‖ * G)^2)).mono' (hm.pow 2).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (h.z i ω) (norm_nonneg _))) 2
  refine integral_mono_of_nonneg (.of_forall (fun _ => sq_nonneg _)) hi
    (.of_forall (fun ω => ?_))
  change (R m (X i ω))^2 ≤ ⟪m,(X i ω).1⟫ ^ 2
  rw [R, real_inner_comm m, mul_pow]
  have ha : (X i ω).2.1 ^ 2 ≤ 1 := by nlinarith [abs_le.mp (h.a i ω)]
  exact mul_le_of_le_one_left (sq_nonneg _) ha

theorem shared (h : Model P X m G δ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∫ ω, K (X i ω) (X j ω) * K (X i ω) (X k ω) ∂P) ≤ ‖m‖^4 + ‖m‖^2 := by
  obtain ⟨he,hb⟩ := h.shared_covariance hij hik hjk
  have hc := he.trans_le hb
  have h₁ : MemLp (fun ω => K (X i ω) (X j ω)) 2 P := h.bounded_lp (h.bounded_edge i j)
  have h₂ : MemLp (fun ω => K (X i ω) (X k ω)) 2 P := h.bounded_lp (h.bounded_edge i k)
  rw [covariance_eq_sub h₁ h₂] at hc
  change (∫ ω, K (X i ω) (X j ω) * K (X i ω) (X k ω) ∂P) -
    (∫ ω, K (X i ω) (X j ω) ∂P) * (∫ ω, K (X i ω) (X k ω) ∂P) ≤ _ at hc
  rw [h.mean_pair hij, h.mean_pair hik] at hc
  linarith only [hc]

end Model
end AHT.Size.PairKernel
