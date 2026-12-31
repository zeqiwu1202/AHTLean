import AHT.Size.PairProducts

/-! # The same-pair contribution to the comparison and the second-moment bound -/

open Filter MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.PairKernel.Model

variable {n : ℕ} {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace Ω] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → Obs V}
  {G δ : ℝ} {m : V} {i j k l : Fin n}

omit [BorelSpace V] [SecondCountableTopology V] [IsProbabilityMeasure P] in
theorem gap_bound (h : Model P X m G δ) (i : Fin n) (ω : Ω) : |gap (X i ω)| ≤ 4 := by
  rw [gap, abs_of_nonneg (sq_nonneg _)]
  have hh := (abs_sub _ _).trans (add_le_add (h.a i ω) (h.b i ω))
  nlinarith [abs_le.mp hh]

omit [IsProbabilityMeasure P] in
theorem bounded_term (h : Model P X m G δ) (i j : Fin n) :
    Bounded X (fun x => term (x i) (x j)) := by
  have hm (k : Fin n) : Measurable (fun x : Fin n → Obs V => (x k).1) := by fun_prop
  refine ⟨?_, 4 * (G^2)^2, fun ω => ?_⟩
  · unfold term gap
    exact Measurable.mul (by fun_prop)
      (((hm i).stronglyMeasurable.inner (𝕜 := ℝ) (hm j).stronglyMeasurable).pow 2).measurable
  · dsimp only [Graph.sample]
    rw [term, abs_mul, abs_pow]
    exact mul_le_mul (h.gap_bound _ _) (pow_le_pow_left₀ (abs_nonneg _)
      (h.inner_bound i j ω) 2) (sq_nonneg _) (by norm_num)

theorem term_bound (h : Model P X m G δ) (hij : i ≠ j) :
    (∫ ω, term (X i ω) (X j ω) ∂P) ≤ G^2 * δ := by
  have hb := h.bounded_term i j
  have he := Graph.resample h.meas h.indep j _ hb.1 (h.integrable hb)
  simp only [term, Function.update_of_ne hij, Function.update_self] at he
  simp_rw [integral_const_mul, h.iso] at he
  have hi : Integrable (fun ω => gap (X i ω)) P := by
    refine (integrable_const (4 : ℝ)).mono' (Measurable.aestronglyMeasurable ?_)
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.gap_bound i ω)
    exact ((h.meas i).snd.fst.sub (h.meas i).snd.snd).pow_const 2
  unfold term
  simp only [Graph.sample] at he
  rw [he]
  have hf (ω : Ω) : 0 ≤ gap (X i ω) := sq_nonneg _
  refine (integral_mono_of_nonneg (.of_forall fun ω => mul_nonneg (hf ω) (sq_nonneg _))
    (hi.const_mul (G^2)) (.of_forall fun ω => ?_)).trans ?_
  · change gap (X i ω) * ‖(X i ω).1‖ ^ 2 ≤ G ^ 2 * gap (X i ω)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h.z i ω) 2) (hf ω)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.mismatch i) (sq_nonneg _)

theorem equal_pair (h : Model P X m G δ) (hij : i ≠ j) :
    (∫ ω, K (X i ω) (X j ω)^2 ∂P) ≤ 4 * G^2 * δ := by
  have hi : Integrable (fun ω => term (X i ω) (X j ω)) P := h.integrable (h.bounded_term i j)
  have hj : Integrable (fun ω => term (X j ω) (X i ω)) P := h.integrable (h.bounded_term j i)
  have hf (ω : Ω) : K (X i ω) (X j ω)^2 ≤
      2 * (term (X i ω) (X j ω) + term (X j ω) (X i ω)) := by
    rw [K, mul_pow, term, term, real_inner_comm (X i ω).1 (X j ω).1, ← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Coupling.residual_product (h.a j ω) (h.b i ω)) (sq_nonneg _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hi.add hj).const_mul 2) (.of_forall hf)).trans ?_
  simp only [Pi.add_apply, integral_const_mul, integral_add hi hj]
  linarith [h.term_bound hij, h.term_bound hij.symm]

theorem int_raw (h : Model P X m G δ) (i j k l : Fin n) :
    Integrable (fun ω => raw X i j ω * raw X k l ω) P := by
  by_cases hij : i = j
  · simp [raw, hij]
  by_cases hkl : k = l
  · simp [raw, hkl]
  simp only [raw, if_neg hij, if_neg hkl]
  exact h.integrable ((h.bounded_edge i j).mul (h.bounded_edge k l))

theorem shared_raw (h : Model P X m G δ) (hn : ¬Overlap.same i j k l)
    (hm : Overlap.meet i j k l) :
    Overlap.second (raw X) P i j k l ≤ ‖m‖^4 + ‖m‖^2 := by
  by_cases hij : i = j
  · simp [Overlap.second, raw, hij]; positivity
  by_cases hkl : k = l
  · simp [Overlap.second, raw, hkl]; positivity
  simp only [Overlap.second, raw, if_neg hij, if_neg hkl]
  unfold Overlap.same at hn
  rcases hm with h₁|h₂|h₃|h₄
  · subst k
    exact h.shared hij hkl (by grind)
  · subst l
    simp_rw [symm (X k _) (X i _)]
    exact h.shared hij (Ne.symm hkl) (by grind)
  · subst k
    simp_rw [symm (X i _) (X j _)]
    exact h.shared (Ne.symm hij) hkl (by grind)
  · subst l
    simp_rw [symm (X i _) (X j _), symm (X k _) (X j _)]
    exact h.shared (Ne.symm hij) (Ne.symm hkl) (by grind)


theorem same_raw (h : Model P X m G δ) (hs : Overlap.same i j k l) (hd : 0 ≤ δ) :
    Overlap.second (raw X) P i j k l ≤ 4 * G^2 * δ := by
  by_cases hij : i = j
  · simp only [Overlap.second, raw, if_pos hij, zero_mul, integral_zero]
    positivity
  rcases hs with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · simpa only [Overlap.second, raw, if_neg hij, ← sq] using h.equal_pair hij
  · simp only [Overlap.second, raw, if_neg hij, if_neg (Ne.symm hij)]
    simp_rw [symm (X j _) (X i _), ← sq]
    exact h.equal_pair hij

theorem disjoint_raw (h : Model P X m G δ) (hd : ¬Overlap.meet i j k l) :
    Overlap.second (raw X) P i j k l ≤ ‖m‖^4 := by
  by_cases hij : i = j
  · simp [Overlap.second, raw, hij]
  by_cases hkl : k = l
  · simp [Overlap.second, raw, hkl]
  simp only [Overlap.second, raw, if_neg hij, if_neg hkl]
  exact (h.disjoint hij hkl hd).le

/-- The actual coupling difference is the scaled sum of the comparison
kernel. All overlap moment assumptions of Overlap.second_bound are proved
above. The remaining bounds concern one observation at a time. -/
theorem second_moment (h : Model P X m G δ) {J w C : ℝ} (hn : 0 < n) (hj : 0 < J)
    (hw : 0 < w) (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (ha : ‖m‖ ^ 4 ≤ C / (n : ℝ) ^ 2) (hb : ‖m‖ ^ 2 ≤ C / n)
    (he : 4 * G ^ 2 * δ ≤ C * J / √(n : ℝ)) :
    (∫ ω, Overlap.scaled (raw X) (n * w * √J) ω ^ 2 ∂P) ≤
      C / w ^ 2 * (5 / J + 2 / √(n : ℝ)) :=
  Overlap.second_bound _ h.int_raw hn hj hw hc
    (fun _ _ _ _ hs => (h.same_raw hs hd).trans he)
    (fun _ _ _ _ hs hm => (h.shared_raw hs hm).trans (add_le_add ha hb))
    (fun _ _ _ _ hs => (h.disjoint_raw hs).trans ha)

theorem integrable_scaled (h : Model P X m G δ) (d : ℝ) :
    Integrable (fun ω => Overlap.scaled (raw X) d ω ^ 2) P :=
  (Overlap.expand _ h.int_raw d).1

end AHT.Size.PairKernel.Model
