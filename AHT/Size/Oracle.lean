import AHT.Size.Products
import AHT.Size.Covariance

/-! # Centering and exact variance of the oracle statistic in Lemma B.12 -/

open Finset Filter MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.Graph

variable {n : ℕ} {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def kernel (X : Fin n → Ω → V) (i k : Fin n) (ω : Ω) :=
  if i = k then 0 else ⟪X i ω, X k ω⟫

def oracle (X : Fin n → Ω → V) (J : ℝ) (ω : Ω) :=
  (∑ i, ∑ k ∈ univ.erase i, ⟪X i ω, X k ω⟫) / (n * √J)

theorem oracle_eq (X : Fin n → Ω → V) (J : ℝ) :
    oracle X J = Overlap.scaled (kernel X) (n * √J) := by
  funext ω
  unfold oracle Overlap.scaled
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [← sum_erase_add _ _ hi, kernel, if_pos rfl, add_zero]
  exact sum_congr rfl (fun _ hj => (if_neg (mem_erase.mp hj).1.symm).symm)

namespace Sample
variable [MeasurableSpace Ω] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → V} {G J : ℝ}

theorem pair_int (h : Sample P X G J) (i k : Fin n) :
    Integrable (fun ω => ⟪X i ω,X k ω⟫) P := by
  simpa only [terms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Function.comp_def, dot, sample] using h.integrable_terms [(i,k)]

theorem pair_prod_int (h : Sample P X G J) (i k l m : Fin n) :
    Integrable (fun ω => kernel X i k ω * kernel X l m ω) P := by
  by_cases hi : i = k
  · simp [kernel, hi]
  by_cases hl : l = m
  · simp [kernel, hl]
  simpa only [terms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Function.comp_def, dot, sample, kernel, if_neg hi, if_neg hl] using h.integrable_terms [(i,k),(l,m)]

variable [CompleteSpace V]

theorem integral_pair_zero (h : Sample P X G J) {i k : Fin n} (hik : i ≠ k) :
    (∫ ω, ⟪X i ω,X k ω⟫ ∂P) = 0 := by
  have hi (j : Fin n) : Integrable (X j) P :=
    (integrable_const G).mono' (h.meas j).aestronglyMeasurable (.of_forall (h.bound j))
  have he := (h.indep.indepFun hik).integral_bilin (𝕜 := ℝ) (hi i) (hi k) (innerSL ℝ)
  rw [h.centered, h.centered, map_zero] at he
  exact he

theorem centered_oracle (h : Sample P X G J) :
    (∫ ω, oracle X J ω ∂P) = 0 := by
  have hi i := integrable_finsetSum (univ.erase i) (fun k _ => h.pair_int i k)
  unfold oracle
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
  suffices (∑ i, ∫ ω, ∑ k ∈ univ.erase i, ⟪X i ω,X k ω⟫ ∂P) = 0 by rw [this, zero_div]
  apply sum_eq_zero
  intro i _
  rw [integral_finsetSum _ (fun k _ => h.pair_int i k)]
  exact sum_eq_zero (fun _ hk => h.integral_pair_zero (mem_erase.mp hk).1.symm)

theorem missing_vertex (h : Sample P X G J) {i k l m : Fin n} (hik : i ≠ k)
    (hil : i ≠ l) (him : i ≠ m) :
    (∫ ω, ⟪X i ω,X k ω⟫ * ⟪X l ω,X m ω⟫ ∂P) = 0 := by
  have he := resample h.meas h.indep i _ (measurable_terms [(i,k),(l,m)])
    (h.integrable_terms [(i,k),(l,m)])
  simp only [terms, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one,
    dot, sample, Function.update_self, Function.update_of_ne hik.symm, Function.update_of_ne hil.symm,
    Function.update_of_ne him.symm] at he
  rw [he]
  have hi : Integrable (X i) P :=
    (integrable_const G).mono' (h.meas i).aestronglyMeasurable (.of_forall (h.bound i))
  simp_rw [integral_mul_const, real_inner_comm (X k _) (X i _), integral_inner hi, h.centered,
    inner_zero_right, zero_mul]
  exact integral_zero _ _

theorem second_kernel (h : Sample P X G J) (i k l m : Fin n) :
    Overlap.second (kernel X) P i k l m =
      if i = k then 0 else if Overlap.same i k l m then J else 0 := by
  by_cases hi : i = k
  · simp [Overlap.second, kernel, hi]
  by_cases hl : l = m
  · have hd : ¬Overlap.same i k l m := by unfold Overlap.same; grind
    simp [Overlap.second, kernel, if_neg hi, if_neg hd, if_pos hl]
  simp only [Overlap.second, kernel, if_neg hi, if_neg hl]
  by_cases hs : Overlap.same i k l m
  · rw [if_pos hs]
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa only [sq] using h.pair hi
    · simp_rw [real_inner_comm (X i _) (X k _), ← sq]
      exact h.pair hi
  rw [if_neg hs]
  have he : (i ≠ l ∧ i ≠ m) ∨ (k ≠ l ∧ k ≠ m) := by unfold Overlap.same at hs; grind
  rcases he with ⟨hil,him⟩|⟨hkl,hkm⟩
  · exact h.missing_vertex hi hil him
  · simp_rw [real_inner_comm (X k _) (X i _)]
    exact h.missing_vertex (Ne.symm hi) hkl hkm

theorem second_oracle (h : Sample P X G J) (hn : 0 < n) (hJ : 0 < J) :
    (∫ ω, (oracle X J ω)^2 ∂P) = Marginal.variance n := by
  rw [oracle_eq]
  exact Overlap.degenerate_second _ h.pair_prod_int hn hJ h.second_kernel

end Sample
end AHT.Size.Graph
